"""Check numbered reports and physical traces shared by the length 13 through 16 sheets."""
from hashlib import sha256
import subprocess
from concurrent.futures import ThreadPoolExecutor

from scan_shape_sources import volunteer_word
from shape_geometry import MIRROR, edge_pattern
from verify import records
from verify_extensions import ROOT, record, window, replay, compile_walkers

COVERAGE = ROOT/"data/coverage"


def check_walk(tmp,a,d,num,z,s,word,seq):
    result = subprocess.check_output([tmp/"number",str(num),z["period"],z["major"],z["minor"],
                                      z["winding"],"500000000"],text=True)
    dx = a["dx"] if s==word else -a["dx"]
    assert result.split()==[str(a["certified_from"]),str(dx),str(a["dy"]),seq]
    replay(a,d,tmp)


def validate(*args):
    with ThreadPoolExecutor(max_workers=3) as pool:
        return validate_sheet(pool,*args)


def validate_sheet(pool,entries, length, sheet, tmp, blank, pilot, archive, counts):
    ledger = {r["rule"]:r for r in records(COVERAGE/"rules.csv") if int(r["length"])<=length}
    assert len(ledger)==(1<<length)-1
    proved = {"atlas","external","replay","repetition"}
    assert sum(r["status"] in proved for r in ledger.values())==counts[0]
    assert sum(r["status"]=="excluded" for r in ledger.values())==counts[1]
    assert sum(r["status"]=="finite" for r in ledger.values())==counts[2]
    assigns = records(COVERAGE/"evidence/assignments.csv")
    desc = {r["id"]:r for r in records(COVERAGE/"evidence/descriptors.csv")}
    assert len(archive.namelist())==3*len(entries)
    assert entries==sorted(entries,key=lambda a:(a["period"],int(a["number"])))
    if blank:
        compile_walkers(tmp)
        subprocess.run(["c++","-std=c++17","-O3",ROOT/"tools/shape_replay.cpp","-o",tmp/"number"],check=True)
    items,rows,pending = {},[],[]
    for i,a in enumerate(entries,2):
        s = a["rule"]
        assert set(s)=={"L","R"} and s.startswith("L")
        d = tmp/s
        d.mkdir()
        compact = length in (15,16) and a["period"]>100000
        files = ("meta.txt","mirror.txt","reads.bin") if compact else ("trace.csv","window.csv","numbered.txt")
        for name in files:
            (d/name).write_bytes(archive.read(s+"/"+name))
        assert len(s)==length
        line = ledger[s]
        assert line["status"] in proved and line["replay_ref"]==f"{sheet}/certificates.csv:{i}"
        num = int(a["number"])
        assert line["volunteer_number"]==str(num) and line["volunteer_id"]==a["highway_id"]
        assert [int(line[k]) for k in ("period","dx","dy")]==[a[k] for k in ("period","dx","dy")]
        assert list(assigns[num-1].values())==[str(num)]+[a["highway_id"]]*3
        z = desc[a["highway_id"]]
        assert int(z["period"])==a["period"]
        assert [int(z[k]) for k in ("major","minor")]==sorted([abs(a["dx"]),abs(a["dy"])],reverse=True)
        assert a["winding"]==z["winding"]
        word = volunteer_word(num)
        assert word==a["numbered_word"] and word in (s,s.translate(MIRROR))
        if compact:
            from long_walks import long_entry
            moves = long_entry(a,d,tmp,blank and (not pilot or a["group"]!="follow-up"))
        else:
            for key in ("trace","window"):
                assert sha256((d/(key+".csv")).read_bytes()).hexdigest()==a[key+"_sha256"]
            trace,t = record(a,d/"trace.csv")
            assert window(a,d,trace)==(a["path"]-1,a["full"]+4*a["period"])
            phase = int(a["phase"])
            assert phase==(a["certified_from"]-a["full"])%a["period"]
            seq = t[phase:]+t[:phase]
            if word!=s:
                seq = seq.translate(MIRROR)
            assert seq==(d/"numbered.txt").read_text().strip()
            assert seq.count("R")-seq.count("L")==4*int(z["winding"])
            assert len(edge_pattern(t)[2])==a["edges_per_repeat"]
            if blank and (not pilot or a["group"]!="follow-up"):
                pending.append(pool.submit(check_walk,tmp,a,d,num,z,s,word,seq))
            moves = "".join(str(r[2]) for r in trace[1:]+trace[:1])
        items[s] = [moves, a["edges_per_repeat"], a["shape_id"][:20], a["traversal_id"], a["group"]]
        if "stratum" in a:
            items[s].append(a["stratum"])
        delay = a["full"]-a["path"]
        rows.append(f'<tr id="row-{s}"><td><a href="#{s}">{s}</a></td><td>{a["period"]:,}</td>'
                    f'<td>({a["dx"]}, {a["dy"]})</td><td>{a["path"]:,}</td><td>{a["pose"]:,}</td>'
                    f'<td>{a["full"]:,}</td><td>{delay:,}</td><td>{num}</td><td>{z["id"]}</td>'
                    f'<td>{a["group"]}</td></tr>')
    for future in pending:
        future.result()
    return items,rows
