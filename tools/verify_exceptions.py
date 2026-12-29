"""Check the 683 recorded splits and the three exceptional single-right highways."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
from hashlib import sha256
import io
from pathlib import Path
import subprocess
import tempfile

from build_shape_index import draw_id, digest
from shape_geometry import DELTAS, edge_pattern, shape_word
from verify_extensions import ROOT, DATA, block, record, replay, table, window
from verify_shapes import common_strip_match

HERE = DATA.parent/"exceptions"
SPECIAL = (65,143,283)
TRACES = {
    65: "83b7cceb7e6985c3d808ef888356639f10e2d02149c193a85037bc0f6b50ae29",
    143:"d316e4a65a1d747f9b7ba796021f503d69f700f5f2fed38b1e2ed9a2a5ef2ccf",
    283:"582e88fc97fe50c5d4e71b9d2ba6f4d17a1bb832ef8056481996aee9e652a9ab",
}


def read(path, checksum):
    assert sha256(path.read_bytes()).hexdigest()==checksum
    with path.open() as f:
        rows = [{k:int(v) for k,v in r.items()} for r in csv.DictReader(f)]
    by_n = {r["n"]:r for r in rows}
    assert len(by_n)==len(rows)
    return by_n


def exceptional(n,triple):
    m = n-2
    a,b,c = triple
    gaps = [0,0,1,2,8,4,4*(m-1),4*(m-1),2,4*(a+2),4*a+2,2,8,4*(b+1),
            4*b,4*(m-1),1,8,2,1,4*m,4*c,4*c,1,4*(m-1)+2,4*(m-1),0,1,4*m]
    t = "".join("R"+"L"*gap for gap in gaps)
    assert len(t)==28*m+8*(a+b+c)+66
    assert len(t)-4*sum(g//4 for g in gaps)==46
    return t


def blocks(r):
    n = r["n"]
    a,b = [tuple(r[k] for k in keys) for keys in ("abc","ABC")]
    special = n in SPECIAL
    assert min(a+b)>=0 and a!=b
    assert tuple(x+y for x,y in zip(a,b))==((n-5,n-4,n-2) if special else (n-2,n-4,n-6))
    make = exceptional if special else block
    return make(n,a),make(n,b)


def inspect(r,a,reference):
    n = r["n"]
    d = HERE/str(n)
    w = "L"*(n-2)+"RL"
    item = dict(rule=w,period=a["period"],dx=a["dx"],dy=a["dy"],certified_from=a["witness_step"],
                path=a["path_start"],pose=a["pose_start"],full=a["full_event_start"])
    trace,turns = record(item,d/"trace.csv")
    assert window(item,d,trace)==(item["path"]-1,item["full"]+4*item["period"])
    assert sha256((d/"trace.csv").read_bytes()).hexdigest()==TRACES[n]
    assert trace[0]==tuple(a[k] for k in ("x","y","incoming_heading","read"))
    assert a["rights"]==turns.count("R")==58
    assert all(a[k]==r[k] for k in ("period","dx","dy"))
    # Use the exact physical clock of the recorded phase. No alignment search.
    cycles,phase = divmod(r["step"]-item["full"],item["period"])
    x,y,h,_ = trace[phase]
    assert (x+cycles*a["dx"],y+cycles*a["dy"],h)==(r["x"],r["y"],r["heading"])
    assert turns[phase:]+turns[:phase]=="".join(blocks(r))
    assert common_strip_match(reference,turns)
    assert edge_pattern(reference)==edge_pattern(turns)
    assert len(edge_pattern(turns)[2])==24
    return item,dict(n=n,path=item["path"],pose=item["pose"],full=item["full"],period=a["period"],
                     dx=a["dx"],dy=a["dy"],entrance=r["step"],phase=phase,witness=a["witness_step"],
                     shape_id=draw_id(edge_pattern(turns)),traversal_id=digest(shape_word(turns)),
                     trace_sha256=TRACES[n],window_sha256=sha256((d/"window.csv").read_bytes()).hexdigest(),
                     plate_sha256=sha256((d/"plate.png").read_bytes()).hexdigest())


def survey():
    rows = read(DATA/"entrances.csv","53af58efc75b3bdcbeccdc1ecd2f1c3a5f246989b2f9c331752ad3847a835bc8")
    pending = read(HERE/"outstanding.csv","eea314e7048165834a68281c382ce97d2339f15fe8eb23a76ba7575b85b8d775")
    assert list(rows)==list(range(7,690)) and len(pending)==608
    assert set(pending)<set(rows) and not set(pending).intersection(SPECIAL)
    assert sum(n<65 for n in pending)==51
    # The old list is still an input. Verify both later batches and their intersection.
    low = read(HERE/"low-newly_checked.csv","8bbfe427417d3b898a1b42812ac2bb23a3d78b0946ab7fb8ffd53d2d47451c38")
    reuse = read(HERE/"reuse.csv","004ee76960b1ee7eb1465ecd16cc539269f12e7a6eff552763c37ef4be03e347")
    combined = read(HERE/"pending-574.csv","c6288ed820cc6b44c029e9f33973e822cbbf74f450e1c98563a276ca3cfa3c1d")
    assert len(low)==16 and len(reuse)==24 and set(low)&set(reuse)=={14,30,33,49,50,53}
    assert all(r==pending[n] for part in [low,reuse,combined] for n,r in part.items())
    assert set(combined)==set(pending)-set(low)-set(reuse)
    assert len(combined)==574 and sum(n<65 for n in combined)==34
    # The joint reduction now also uses the blank proofs for 41, 45 and 9.
    after_nine = read(HERE/"pending-571.csv","e4c88d40c9f9fd8addf01859774414b0e452cf84ea072779f68b779c39f9fd29")
    old_low = read(HERE/"pending-low-31.csv","ff7967e0386114569840ceb9c6632756a689c22ab4aaafc74634fe6f689eb562")
    assert after_nine=={n:r for n,r in combined.items() if n not in (9,41,45)}
    assert old_low=={n:r for n,r in after_nine.items() if n<65}
    assert len(after_nine)==571 and len(old_low)==31 and sum(x["completed_rights"] for x in old_low.values())==8638096128
    # The five full joins are checked in After61x38x55x48x42.lean.
    after_five = read(HERE/"pending-566.csv","24cc2c9185af71247e00ec7c3df8f598d6156040103787a77d026758a9170985")
    low_five = read(HERE/"pending-low-26.csv","e075b5b1519ef40584189a3bda736eb37c36bca69d62edbe5f1c4f750a3d428e")
    assert after_five=={n:r for n,r in after_nine.items() if n not in (61,38,55,48,42)}
    assert low_five=={n:r for n,r in after_five.items() if n<65}
    assert len(after_five)==566 and len(low_five)==26
    assert sum(x["completed_rights"] for x in low_five.values())==8141545344
    # AfterSeven.lean proves both filtered lists and their relation.
    seven = {20,24,26,31,43,51,52}
    after_seven = read(HERE/"pending-559.csv","aff6bef9c5ae0fc91178b214996b18df47fd14a7af8b0c1e76f8ce808353143f")
    low_seven = read(HERE/"pending-low-19.csv","8f57627f2e109cc1e3f14f680af4bf06a273aa3bce6baa3bb3c7973b846b2520")
    assert seven <= set(low_five)
    assert after_seven=={n:r for n,r in after_five.items() if n not in seven}
    assert low_seven=={n:r for n,r in after_seven.items() if n<65}
    assert len(after_seven)==559 and len(low_seven)==19
    assert sum(x["completed_rights"] for x in low_seven.values())==7157628160
    # After39.lean removes only the length-39 blank start.
    current = read(HERE/"pending.csv","9837c6f67286669aa22d7cb9ecd72e7c33ec45e81f52efd668ad64efdc86f652")
    below = read(HERE/"pending-low.csv","a3e89daaa9b933d766f9495e595865d71cacfe7fe096255c093d383ff727cd99")
    assert 39 in low_seven
    assert current=={n:r for n,r in after_seven.items() if n != 39}
    assert below=={n:r for n,r in current.items() if n<65}
    assert len(current)==558 and len(below)==18
    assert sum(x["completed_rights"] for x in below.values())==6998986752
    result = []
    for n,r in rows.items():
        if n in pending:
            assert all(r[k]==v for k,v in pending[n].items())
        first,second = blocks(r)
        special = n in SPECIAL
        assert first.count("R")==second.count("R")==r["rights_per_block"]==(29 if special else 21)
        assert len(first+second)==r["period"]==(80*n-68 if special else 56*n-52)
        assert first!=second
        h = r["heading"]
        x = y = 0
        small = ""
        for part in (first,second):
            # Further complete circuits on the same square add no new edges.
            for run in part[1:].split("R"):
                small += "R"+"L"*(len(run)%4+4*(len(run)>=4))
        for t in small:
            h = (h+(1 if t=="R" else -1))%4
            x += DELTAS[h][0]
            y += DELTAS[h][1]
        assert (x,y,h)==(r["dx"],r["dy"],r["heading"]),n
        sid = draw_id(edge_pattern(small))
        expected = "a4f247deee76e60d0f99" if special else "91bc7006e78512e53b53"
        assert sid[:20]==expected,(n,sid)
        result.append(dict(**r,first_moves=len(first),second_moves=len(second),shape_id=sid,
                           lean_status="outstanding" if n in current else "verified"))
    return result


def check(blank=False,write=False):
    rows = survey()
    onsets = read(HERE/"exception_onsets.csv","3d43216e6bf4a46db9947279b206162db870e1b0dc4f2c47ecdf2ae451aa0108")
    assert tuple(onsets)==SPECIAL
    reference = "".join("LLLRL"[r[-1]] for r in table(ROOT/"data/traces/LLLRL.csv"))
    items,records = zip(*(inspect(rows[n-7],onsets[n],reference) for n in SPECIAL))
    assert len({r["traversal_id"] for r in records})==3
    for name,values in (("classification",rows),("certificates",records)):
        text = io.StringIO()
        writer = csv.DictWriter(text,fieldnames=list(values[0]),lineterminator="\n")
        writer.writeheader()
        writer.writerows(values)
        path = HERE/(name+".csv")
        if write:
            path.write_text(text.getvalue())
        assert path.read_text()==text.getvalue()
    if blank:
        with tempfile.TemporaryDirectory() as folder:
            tmp = Path(folder)
            for compiler,std,source,name in (("cc","c11","check_window.c","forward"),("c++","c++17","replay.cpp","replay")):
                subprocess.run([compiler,"-O3","-DWIDE_TAPE","-std="+std,ROOT/"tools"/source,"-o",tmp/name],check=True)
            with ThreadPoolExecutor(max_workers=3) as pool:
                tasks = [pool.submit(replay,a,HERE/str(n),tmp) for a,n in zip(items,SPECIAL)]
                for n,task in zip(SPECIAL,tasks):
                    task.result()
                    print("Both literal replays agree at length",n,flush=True)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true",help="Repeat both walks from blank at all three lengths.")
    parser.add_argument("--write",action="store_true",help="Rebuild the classification and certificate tables.")
    args = parser.parse_args()
    check(args.blank,args.write)
    print("683 splits, 125 formal cases, 558 outstanding (18 below 65), 3 exceptional periods and the 24-edge match checked.")
