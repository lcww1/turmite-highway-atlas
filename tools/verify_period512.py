"""Check the archived evidence. Use --blank to repeat three physical walks."""
import argparse
import json
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from drawing_512 import DATA, WORD, split
from verify import records
from verify_extensions import record, window, compile_walkers, replay
from shape_geometry import MIRROR, edge_pattern
from scan_shape_sources import volunteer_word


def check(tmp):
    root = DATA/"period-512"
    info = json.loads((root/"certificate.json").read_text())
    a = info["record"]
    d = root/WORD
    for key in ("trace","window"):
        assert sha256((d/(key+".csv")).read_bytes()).hexdigest()==a[key+"_sha256"]
    assert (d/"trace.csv").read_bytes()==(DATA/"traces"/(WORD+".csv")).read_bytes()
    trace,t = record(a,d/"trace.csv")
    window(a,d,trace)
    assert (a["rule"],a["period"],a["dx"],a["dy"])==(WORD,512,-2,-6)
    v = info["volunteer"]
    assert volunteer_word(v["number"])==WORD and v["id"]==60
    assert (v["period"],v["major"],v["minor"],v["winding"])==(512,6,2,-1)
    b = info["numbered_replay"]
    assert t[b["phase"]:]+t[:b["phase"]]==b["turns"]
    s = info["published_cycle"]
    rect, = records(root/"rectangle.csv")
    assert rect["rule"]==s["word"]==WORD.translate(MIRROR) and rect["ok"]=="True"
    assert (int(rect["P"]),-int(rect["dx"]),-int(rect["dy"]),int(rect["onset"]),int(rect["t"]))==(
        a["period"],a["dx"],a["dy"],a["path"],a["certified_from"])
    assert (t[s["phase"]:]+t[:s["phase"]]).translate(MIRROR)==s["turns"]
    p,missing = split()
    major,minor,edges = edge_pattern(t)
    assert (major,minor,len(edges))==(6,2,153)
    # An independent membership check uses actual translated edges. The
    # physical x span bounds every copy that could intersect this shift.
    span = max(x for x,y in p)-min(x for x,y in p)+2
    copies = {tuple(sorted(((x-2*k,y-6*k),(u-2*k,v-6*k)))) for k in range(-span,span+1)
              for (x,y),(u,v) in zip(p,p[1:])}
    fails = [i for i,((x,y),(u,v)) in enumerate(zip(p,p[1:]))
             if tuple(sorted(((x-1,y-3),(u-1,v-3)))) not in copies]
    assert fails==sorted(i for steps in missing for i in steps)
    if tmp:
        replay(a,d,tmp)
        subprocess.run(["c++","-O3","-std=c++17",DATA.parent/"tools/shape_replay.cpp","-o",tmp/"number"],check=True)
        assert subprocess.check_output([tmp/"number","362","512","6","2","-1","50000000"],text=True).split()==[
            str(b["clock"]),str(b["dx"]),str(b["dy"]),b["turns"]]
    print("Period 512, three onsets, two earlier cycles, 71 pairs and 11 unmatched edges checked.")


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--blank", action="store_true")
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder) if p.parse_args().blank else None
        if tmp:
            compile_walkers(tmp)
        check(tmp)
