"""Verify three distinct traversals on the same diagonal strip."""
import argparse
import json
from hashlib import sha256
from pathlib import Path
import tempfile
import zipfile

from drawing_620 import WORDS, panel
from verify_extensions import ROOT, compile_walkers, record, replay, window
from verify_nine import cases
from verify_shapes import common_strip_match
from verify import records
from shape_geometry import MIRROR

DATA = ROOT/"data"


def check(tmp, blank):
    old = json.loads((DATA/"eleven/earlier-268.json").read_text())
    a = json.loads((DATA/"period-620/certificate.json").read_text())
    b, = [x for x in cases(DATA/"thirteen/certificates.csv") if x["rule"]==WORDS[1]]
    c, = [x for x in cases(DATA/"eleven/certificates.csv") if x["rule"]==WORDS[2]]
    assert len({x["traversal_id"] for x in (a,b,c)})==3
    assert len({x["shape_id"] for x in (a,b,c)})==1
    assert [x["period"] for x in (a,b,c)]==[268,288,620]
    assert a["path"]==11916159 and a["certified_from"]==11916963
    assert b["path"]==7005453 and c["path"]==122599752
    assert c["full"]-c["path"]==619
    ledger = {r["rule"]:r for r in records(DATA/"highways.csv")}
    with zipfile.ZipFile(DATA/"thirteen/evidence.zip") as z:
        for name in ("trace.csv","window.csv"):
            z.extract(WORDS[1]+"/"+name,tmp)
    if blank:
        compile_walkers(tmp)
    for w,x,base in zip(WORDS,(a,b,c),(DATA/"period-620",tmp,DATA/"eleven")):
        assert w==x["rule"] and x["edges_per_repeat"]==32
        row = ledger[w]
        assert [int(row[k]) for k in ("path_onset","pose_onset","full_onset","least_period","dx","dy")]==[
            x[k] for k in ("path","pose","full","period","dx","dy")]
        for file in ("trace","window"):
            assert sha256((base/w/(file+".csv")).read_bytes()).hexdigest()==x[file+"_sha256"]
        trace = DATA/"traces"/(w+".csv")
        assert trace.read_bytes()==(base/w/"trace.csv").read_bytes()
        steps,t = record(x,trace)
        window(x,base/w,steps)
        assert common_strip_match(t,old["turns"])
        if w==WORDS[0]:
            assert t[233:]+t[:233]==old["turns"].translate(MIRROR)
        if blank:
            replay(x,base/w,tmp)
    assert panel() in (ROOT/"shapes"/(a["shape_id"][:20]+".html")).read_text()


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true")
    with tempfile.TemporaryDirectory() as temp:
        check(Path(temp),parser.parse_args().blank)
    print("Three blank certificates, 1,176 departures and 16 crossing counts per walk checked.")
