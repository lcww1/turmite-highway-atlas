"""All-time bounds are kept separate from finite windows and kernel proofs."""
from hashlib import sha256
from coverage_summary import ROOT, read

FILE = "data/sweep/excursions.csv"
FIELD = "17bd01e48275c685e12b9b602ab2f6009aae4ca9"
LEAN = "ab58e739d766bbda5ca7f40041e936fc698af038"
FOLDER = "data/short-sweep/excursions/"
BASE = "studies/return-excursions/"
EXPANDING = ("LLLLLRLL", "LLLLRLLL", "LRRRLLLR", "LLRRLRLL")


def bounds():
    if sha256((ROOT / FILE).read_bytes()).hexdigest() != "f33f86c573259edc60ea7b2e4109b0f8fc1eca1c2c2ed6ab8db5c74583c860a5":
        raise ValueError("Review the pinned excursion study")
    rows = read(FILE)
    for r in rows:
        assert 4 * int(r["return_count"]) + 2 == int(r["period_factor"])
    return {r["rule"]: dict(r, line=n) for n, r in enumerate(rows, 2)}


def add_excursions(c, words):
    data = bounds()
    specs = [
        ("age","age_limsup","nonzero read age limsup >=","age",["clocks","ledger"]),
        ("radius","return_radius_limsup","nonzero first-return radius limsup >=","radius",["boxes","trails"]),
        ("period_factor","period_factor","period / maximum absolute drift component >=","returns",["frontier","restart"]),
        ("axis_span","axis_span","span of either coordinate in every tail >=","axis",["strip"]),
        ("diagonal_span","diagonal_span","span of either x+y or x-y in every tail >=","diagonal",["strip"])
    ]
    for w in words:
        root = w if w in data else w[:len(w)//2]
        r = data[root]
        for field, key, assertion, folder, programs in specs:
            condition = "if the path translates with nonzero drift" if field=="period_factor" else ""
            cid = c.add(w,key,r[field],assertion,condition)
            if root != w:
                c.cite(cid,"repetition","colour projection preserves paths and lifts nonzero root reads",
                       FILE,locator=r["line"],basis=root+"/"+key)
                continue
            c.cite(cid,"derivation","bound from the indicated finite search",FILE,locator=r["line"])
            for program in programs:
                directory = FOLDER+folder+"/"
                if folder in ("age","radius"):
                    audit = program+".csv"
                elif folder=="returns":
                    audit = ("data/"+root+".csv" if program=="frontier" else "checks/"+root+".chk")
                else:
                    audit = "steps.csv" if folder=="diagonal" else "strip.csv"
                c.cite(cid,"exhaustive-search","external finite search and proof in "+folder+"/README.md",
                       directory+program+".cpp",repo="lcww1/turmite-field-atlas",rev=FIELD,
                       audit=directory+audit,access="pinned-source",command="python3 -B "+FOLDER+"verify.py --full")
    for w in EXPANDING:
        module,mode = ("WestReads","west") if w=="LLRRLRLL" else ("SquareReads","squares")
        cid = c.add(w,"deep_reads","unbounded","ages and radii of nonzero first returns")
        c.lean(cid,LEAN,BASE+"applications/"+module+".lean",
               "TurmiteLean.Highways.Excursions."+w+"_reads","unbounded at arbitrarily late times outside every finite set",
               BASE+"applications/"+module+".txt","python3 -B "+BASE+"expansions.py "+mode)
