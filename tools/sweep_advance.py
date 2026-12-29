"""Build the sweep chapter and port its two offline explorers to the Atlas.
With --field, use a checkout of turmite-field-atlas containing the pinned study.
Without it the offline checks use just the tracked evidence and page template.
"""
import argparse
import csv
import hashlib
from pathlib import Path
from atlas_navigation import ROOT, mast, foot

PIN = "4cd95bac23cceff39930fbfdaf13c739da95187b"
LEAN = "c4ed13bae311e7c92715c306a3c8eda235ba4492"
F = "https://github.com/lcww1/turmite-field-atlas"
STORE = F + "/tree/" + PIN + "/data/short-sweep"
DATA = STORE + "/advance"
SOURCE = DATA.replace("/tree/", "/blob/")
PROOF = "https://github.com/lcww1/turmite-lean/tree/" + LEAN + "/studies/short-sweep/advance"
DOWNLOAD = F + "/releases/tag/sweep-advance-20261216"
OUT = ROOT / "data/sweep/advance"
PICS = ["triangle/triangle.png", "routes/periods.png", "joint/output/census.png",
        "forecast/forecast.png", "arrivals/output/burst.png"]
TABLES = ["routes/data/scores.csv","routes/data/matches.csv","joint/output/parent.csv",
          "joint/output/exceptions.csv","forecast/output/test-brier.csv",
          "arrivals/output/ranked.csv", "arrivals/output/early.events"]


def adapt(study):
    # Only the navigation changes. The embedded orders, cells and radius counts
    # are the original study records. The downloadable ZIP keeps offline paths.
    route = (study/"explore.html").read_text()
    for before, after in [
        ('href="README.md">Four-strand report','href="../../../sweep-results.html#orders">Back to the sweep'),
        ('href="routes/README.md"', 'href="'+PROOF+'/routes"'),
        ('href="growth/README.md"', 'href="'+DATA+'/growth"'),
        ("$('proof').href=obj.proof;", "$('proof').href='"+SOURCE+"/'+obj.proof;"),
        ("$('seed').href='routes/seeds/", "$('seed').href='"+SOURCE+"/routes/seeds/")]:
        assert route.count(before)==1, before
        route=route.replace(before,after)
    shell=(study/"joint/packing.html").read_text()
    for before,after in [
        ('href="PARENTS.md">Overflow study','href="../../../sweep-results.html#llrr">Back to the sweep'),
        ('href="output/exceptions.csv"', 'href="exceptions.csv"'),
        ('href="README.md"', 'href="'+DATA+'/joint"'),
        ('href="../README.md">Four-strand report', 'href="../../../sweep-results.html">All results')]:
        assert shell.count(before)==1, before
        shell=shell.replace(before,after)
    return {"orders.html":route.encode(), "packing.html":shell.encode()}


def files(study):
    result=adapt(study)
    for name in PICS+TABLES:
        result[Path(name).name]=(study/name).read_bytes()
    for name in ["blank.csv","validated.csv","LLRLRRLLLLLLLLLR.proof"]:
        result[name]=(study.parent/"prefix/output"/name).read_bytes()
    return result


def intro():
    return """<section id="mechanisms" aria-labelledby="mechanisms-title" style="margin:1.6rem 0;padding:1.1rem 1.3rem;background:#edf5f1;border-left:4px solid #176561">
<p style="margin:0;font-size:.9rem">18 December 2026 · Follow-up to the short-rule sweep</p>
<h2 id="mechanisms-title" style="margin-top:.45rem"><a href="sweep-mechanisms.html">Why did the walker take 34,188 extra steps?</a></h2>
<p>At column 135,608 a walker turned north where the earlier path turned south. <a href="sweep-mechanisms.html#crossing">Step through the three reads</a> that explain the first failed forecast. Two open 21-letter walks also have <a href="sweep-mechanisms.html#edges">new results through eight billion moves</a>.</p>
<ul>
<li><a href="sweep-mechanisms.html#memory">How much history is enough?</a> Compare six starting boards and try different memory windows.</li>
<li><a href="sweep-mechanisms.html#discovery">How long can a discovery take?</a> Follow blank <code>LLRR</code> through 16,777,215 complete gaps.</li>
<li><a href="sweep-mechanisms.html#entrance">What makes a highway entrance possible?</a> See which cells can stay blank in 56 new preparations.</li>
</ul>
<p><a href="sweep-mechanisms.html#evidence">Data, formal proofs and download</a> · <a href="open-problems.html#questions">Open problems</a></p>
</section>
<section id="decisions" aria-labelledby="decisions-title" style="margin:1.6rem 0;padding:1rem 1.3rem;background:#eff5ef;border-left:4px solid #176561">
<p style="margin:0;font-size:.9rem">17 December 2026 · Beyond the 236 short words</p>
<h2 id="decisions-title" style="margin-top:.45rem"><a href="sweep-decisions.html">How much of a turmite’s future can we predict?</a></h2>
<p>A formula got 17,710 consecutive crossing times exactly right. It was right only once in the next 21,895. <a href="sweep-decisions.html#timing">Explore the point where the forecast fails</a>.</p>
<p>Among 304 longer words, 265 reached highways and 37 have verified expanding paths. Two remain open. <a href="sweep-switches.html">Try the 265 last-turn switches</a> or see <a href="sweep-decisions.html#memory">why finite memory characterises a highway</a>.</p>
<p><a href="sweep-decisions.html#discovery">Earlier LLRR audit at 250 billion moves</a> · <a href="sweep-decisions.html#single">Five new blank-start proofs</a> · <a href="sweep-decisions.html#evidence">Evidence and download</a></p>
</section>
<section id="advance" aria-labelledby="advance-title" style="border-block:1px solid #a9bfba;margin:1.6rem 0;padding:.4rem 0">
<h2 id="advance-title" style="margin-top:.6rem"><a href="sweep-results.html">When does a walk keep growing instead of repeating?</a></h2>
<p>One nine-letter rule fills a triangle forever. Another starts repeating after 756,289,068 moves. These two proofs extend the original survey. Its 236 short words still include <strong>50 verified highways</strong>.</p>
<p><a href="sweep-results.html#triangle">The triangle proof</a> · <a href="sweep-results.html#single-right">The first repeat</a> · <a href="sweep-results.html#orders">Sixteen reconstructed highways</a> · <a href="sweep-results.html#llrr">Two LLRR counterexamples</a> · <a href="sweep-results.html#waits">Thirteen discoveries</a> · <a href="sweep-results.html#forecast">Forecasts</a></p>
</section>"""


def page():
    text=(ROOT/"tools/sweep-results.template").read_text()
    for tag,value in {"MAST":mast("Studies"),"FOOT":foot(),"STORE":STORE,"DATA":DATA,
                      "SOURCE":SOURCE,"PROOF":PROOF,"RELEASE":DOWNLOAD}.items():
        assert "@"+tag+"@" in text
        text=text.replace("@"+tag+"@",value)
    assert "@" not in text
    return text


def verify():
    def rows(f):
        with (OUT/f).open() as fp:return list(csv.DictReader(fp))
    scores=[r for r in rows("scores.csv") if r["group"]=="all"]
    assert [tuple(int(r[k]) for k in ("words","proved","previous","enlarged"))
            for r in scores]==[(64,58,51,51),(80,72,66,66)]
    assert len(rows("matches.csv"))==16
    assert len(rows("validated.csv"))==31 and len(rows("blank.csv"))==32
    parent=rows("parent.csv")
    assert [int(r["area"]) for r in parent]==[7472366,8063730]
    for r in parent:
        v,s,t=[int(r[k]) for k in ("O","s32","sites")]
        assert v*v>40*s and v*v<=40*t and 64*v<=s
    x=rows("exceptions.csv")
    assert len(x)==15 and sum(int(r["retreat64"])>0 for r in x)==13
    assert max(int(r["retreat64"]) for r in x)==7
    scores={r["task"]:r for r in rows("test-brier.csv")}
    for k,n,b,pct,d in [("window-time",75496,128,0.016,3),("first",5131,472,31.9,1),("pair",5128,223,13.4,1)]:
        r=scores[k]
        assert (int(r["known"]),int(r["positive"]))==(n,b)
        assert round(-100*float(r["difference"])/float(r["reference"]),d)==pct
    ev=(OUT/"early.events").read_text().splitlines()
    assert len(ev)==13 and ev[0]=="13370,1101171052667,-44,-11,3"
    assert int(ev[-1].split(",")[1])-int(ev[0].split(",")[1])==83
    assert [(r["length"],r["x"],r["y"]) for r in rows("ranked.csv")if r["first_rank"]=="1"]==[
        ("18","-46","-13"),("23","-24","2"),("23","-23","3")]
    with (ROOT/"data/single-right/exceptions/pending.csv").open()as fp:
        open_cases={int(r["n"])for r in csv.DictReader(fp)}
    assert len(open_cases)==558 and sum(n<65 for n in open_cases)==18 and not {9,41,45,61,38,55,48,42,20,24,26,31,43,51,52,39}&open_cases


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--field",type=Path)
    ap.add_argument("--write",action="store_true")
    args=ap.parse_args()
    if not __debug__:raise SystemExit("Enable assertions")
    if args.field:
        dest=files(args.field/"data/short-sweep/advance")
        for name,data in dest.items():
            if args.write:(OUT/name).write_bytes(data)
            assert (OUT/name).read_bytes()==data,name
    paths=sorted([p for p in OUT.iterdir() if p.is_file() and p.name!="SHA256SUMS"])
    manifest="".join(hashlib.sha256(p.read_bytes()).hexdigest()+"  "+p.name+"\n"for p in paths)
    if args.write and args.field:(OUT/"SHA256SUMS").write_text(manifest)
    assert (OUT/"SHA256SUMS").read_text()==manifest
    verify()
    html=page()
    if args.write:(ROOT/"sweep-results.html").write_text(html)
    assert (ROOT/"sweep-results.html").read_text()==html
    print("Verified the two explorers, figures, coverage slice, 558 obligations, 15 exceptional gaps and held-out scores.")


if __name__=="__main__":
    main()
