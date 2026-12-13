"""Check all four eleven-letter volunteer reports and coverage through length 12."""
import argparse
from collections import Counter
from hashlib import sha256
from html import escape
import json
from pathlib import Path
import subprocess
import tempfile

from build_shape_index import document
from scan_shape_sources import volunteer_word
from shape_geometry import MIRROR, edge_pattern
from verify import records
from verify_extensions import ROOT, record, window, replay, compile_walkers, table
from verify_nine import cases, preview
from verify_shapes import common_strip_match

DATA = ROOT/"data/eleven"
COVERAGE = ROOT/"data/coverage"


def check(tmp):
    ledger = [r for r in records(COVERAGE/"rules.csv") if int(r["length"])<=12]
    assert len({r["rule"] for r in ledger})==len(ledger)==4095
    counts = Counter(r["status"] for r in ledger)
    assert counts["report"]==0 and counts["finite"]==3129 and counts["excluded"]==336
    proved = {"atlas","external","replay","repetition"}
    assert sum(counts[k] for k in proved)==630
    for n,total in [(11,146),(12,282)]:
        assert sum(r["status"] in proved for r in ledger if int(r["length"])==n)==total
    assigns = records(COVERAGE/"evidence/assignments.csv")
    desc = {r["id"]:r for r in records(COVERAGE/"evidence/descriptors.csv")}
    index = {r["rule"]:r for r in records(ROOT/"data/shape-members.csv")}
    old = json.loads((DATA/"earlier-268.json").read_text())
    assert len(old["turns"])==268 and old["mirror"]=="RRLLRLRLR"
    entries = list(cases(DATA/"certificates.csv"))
    assert [a["period"] for a in entries]==[236,276,380,620]
    assert len({a["shape_id"] for a in entries})==3
    if tmp:
        subprocess.run(["c++","-std=c++17","-O3",ROOT/"tools/shape_replay.cpp","-o",tmp/"number"],check=True)
    items,rows = [],[]
    for i,a in enumerate(entries,2):
        s = a["rule"]
        d = DATA/s
        assert len(s)==11
        line, = [r for r in ledger if r["rule"]==s]
        assert line["status"] in proved and line["replay_ref"]==f"eleven/certificates.csv:{i}"
        num = int(a["volunteer_number"])
        assert line["volunteer_number"]==str(num)
        assert list(assigns[num-1].values())==[str(num)]+[a["highway_id"]]*3
        z = desc[a["highway_id"]]
        assert int(z["period"])==a["period"]
        assert [int(z[k]) for k in ("major","minor")]==sorted([abs(a["dx"]),abs(a["dy"])],reverse=True)
        assert a["numbered_winding"]==z["winding"]
        word = volunteer_word(num)
        assert word==a["numbered_word"] and word in (s,s.translate(MIRROR))
        for key in ("trace","window"):
            assert sha256((d/(key+".csv")).read_bytes()).hexdigest()==a[key+"_sha256"]
        trace,t = record(a,d/"trace.csv")
        window(a,d,trace)
        phase = int(a["numbered_phase"])
        assert phase==(a["certified_from"]-a["full"])%a["period"]
        seq = t[phase:]+t[:phase]
        if word!=s:
            seq = seq.translate(MIRROR)
        assert seq==(d/"numbered.txt").read_text().strip()
        assert seq.count("R")-seq.count("L")==4*int(z["winding"])
        assert len(edge_pattern(t)[2])==a["edges_per_repeat"]
        if tmp:
            result = subprocess.check_output([tmp/"number",str(num),z["period"],z["major"],z["minor"],
                                              z["winding"],"500000000"],text=True)
            dx = a["dx"] if s==word else -a["dx"]
            assert result.split()==[str(a["certified_from"]),str(dx),str(a["dy"]),seq]
            replay(a,d,tmp)
        ref = a["indexed_drawing"]
        if ref:
            assert index[ref]["shape_id"]==a["shape_id"]
            name = index[ref]["trace_rule"]
            turns = "".join(name[c] for _,_,_,_,c in table(ROOT/"data/traces"/(name+".csv")))
            assert common_strip_match(t,turns)
            link = f'<a href="shapes/{a["shape_id"][:20]}.html">Drawing shared with {ref}</a>'
        else:
            assert a["period"]==620 and common_strip_match(t,old["turns"])
            link = f'<a href="{old["source"]}">Earlier 268-move drawing</a>'
            events = table(d/"window.csv")
            assert events[0][0]==a["path"]-1
            assert (events[619][-1],events[1239][-1])==(3,4) and s[3]==s[4]=="L"
            assert a["full"]-a["path"]==619
        rows.append(f'<tr><td><a href="#{s}">{s}</a></td><td>{a["period"]}</td>'
                    f'<td>({a["dx"]:+d}, {a["dy"]:+d})</td><td>{a["path"]:,}</td>'
                    f'<td>{a["pose"]:,}</td><td>{a["full"]:,}</td><td>{a["full"]-a["path"]}</td></tr>')
        items.append(f"""<article id="{s}"><h2>{s} · {a['period']} moves</h2>
{preview(trace,a)}
<p>{a['edges_per_repeat']} edges per spatial repeat · {link}</p>
<p><a href="data/eleven/{s}/trace.csv">Physical trace</a> · <a href="data/eleven/{s}/window.csv">Onset window</a> · <a href="coverage.html#{s}">Coverage</a></p>
<p><a href="{escape(a['source'])}">Volunteer {num:,}</a> · Highway ID {z['id']} · <a href="data/eleven/{s}/numbered.txt">Replayed turns</a></p></article>""")
    body = f"""<p class="breadcrumb"><a href="coverage.html">Rule coverage</a> · Length 11</p>
<h1>Four final reports through length twelve</h1>
<p>All <strong>621 reported highways</strong> in the survey through twelve letters have propagation proofs. Of the 4,095 L-first words in that range, 630 now have a proved highway, 336 have proofs excluding highways and 3,129 remain unresolved. The <a href="sweep.html">later field studies</a> add three eleven-letter highways beyond those reports.</p>
<p>These four were the last reports awaiting proof. The volunteer records supplied periods and unsigned drift magnitudes. We replayed the numbered words and the exact L-first rules from blank. An independent forward walk checked all 1,512 departures and all three onset clocks.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Onsets in completed moves"><table><thead><tr><th>Rule</th><th>Period</th><th>Drift</th><th>Path</th><th>Heading too</th><th>Full event</th><th>Full − path</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table></div>
<h2>One move short of an entire period</h2>
<p>For <a href="#LLLLLLLRRRL">LLLLLLLRRRL</a>, the path repeats from move 122,599,752. Another 618 moves later the ant reads colour 3 where the corresponding later visit reads 4. Both turn left. The last colour mismatch disappears on the next move, 619 moves after path onset.</p>
<h2>Four walks on three drawings</h2>
<p>North is up. The open circle starts a full period and the orange dot marks its end. The 236- and 276-move walks share the same 20-edge drawing. All three drawings have earlier examples. The numbered turn files are reconstructions from the published rules.</p>
<div class="drawing-grid">{''.join(items)}</div>
<p>All three archived assignment maps agree. The individual volunteer pages were unavailable during the checks. <a href="data/eleven/certificates.csv">Certificates and digests</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.18.0/SOURCES.md#eleven-letter-reports">Archived sources</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.18.0/METHODS.md#eleven-letter-reports">Reproduction</a></p>"""
    return document("Eleven-letter reports",'<a href="coverage.html">Coverage</a><a href="shapes.html">Shapes</a>',body)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true",help="Recompute numbered and literal trajectories")
    parser.add_argument("--write",action="store_true",help="Regenerate eleven.html")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp) if args.blank else None
        if tmp:
            compile_walkers(tmp)
        page = check(tmp)
        if args.write:
            (ROOT/"eleven.html").write_text(page)
        assert (ROOT/"eleven.html").read_text()==page
    print("Four volunteer assignments, 1,512 departures and 630 proofs through length 12 checked.")
