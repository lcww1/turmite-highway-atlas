"""All-time bounds are kept separate from finite windows and kernel proofs."""
from hashlib import sha256
from coverage_summary import ROOT, read

FILE = "data/sweep/excursions.csv"
FIELD = "75aff53b9795bb621ce105aba3042bdce81aaa0a"
LEAN = "ab58e739d766bbda5ca7f40041e936fc698af038"
FOLDER = "data/short-sweep/excursions/"
IND = "data/short-sweep/induction/"
KERNEL = "studies/radius-induction/"
RADIUS_REV = "65f63b42cd2a2a8880ad1e19f5f827fa7ec637d3"
BASE = "studies/return-excursions/"
EXPANDING = ("LLLLLRLL", "LLLLRLLL", "LRRRLLLR", "LLRRLRLL")


def bounds():
    if sha256((ROOT / FILE).read_bytes()).hexdigest() != "eb0bb0cf7e1f4f412b70791dbc089288faa77315149f94a919ee8edd0903f055":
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
            if root=="LRL" and key=="return_radius_limsup":
                entrance(c,cid)
                continue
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
        if root in ("LRL","LRLL"):
            factor = int(r["period_factor"])
            unit = c.add(w,"unit_diagonal","impossible","translation with both drift components of magnitude one")
            c.cite(unit,"mathematical-proof","ordered visits at the top three transverse levels",
                   IND+"diagonal/UNIT.md",repo="lcww1/turmite-field-atlas",rev=FIELD,access="pinned-source")
            for key,mul,parity in (("period_mod_0",2,0),("period_mod_2",3,2)):
                cid = c.add(w,key,str(factor*mul),"period >=","if translating and P mod 4 = "+str(parity))
                c.cite(cid,"derivation","displacement parity and minimum nonzero drift",FILE,
                       basis=w+"/period_factor",locator=r["line"])
                if parity:
                    c.cite(cid,"derivation","unit diagonal displacement excluded", FILE,basis=unit,locator=r["line"])
        if root=="LRL":
            cid = c.add(w,"kernel_radius","4","nonzero first-return radius limsup >=")
            c.lean(cid,RADIUS_REV,KERNEL+"Applications.lean",
                   "TurmiteLean.Highways.Radius."+("LRL_four" if w==root else "LRL_powers"),
                   "arbitrarily late first returns outside any finite set",KERNEL+"axioms.txt",
                   "python3 -B "+KERNEL+"check.py")
            for radius,wait in ((5,280),(6,105850)):
                key="return_window_"+str(radius)
                cid=c.add(w,key,str(wait),"every block of this many departures",
                          "contains a nonzero first return of radius at least "+str(radius))
                if w!=root:
                    c.cite(cid,"repetition","same positions and nonzero root reads lift",FILE,
                           basis=root+"/"+key,locator=r["line"])
                elif radius==5:
                    for unit_name in ("quiet","axisquiet"):
                        c.cite(cid,"exhaustive-search","all quiet turn histories at radius four",
                               IND+"graph/"+unit_name+".cpp",repo="lcww1/turmite-field-atlas",rev=FIELD,
                               audit=IND+"graph/quiet.csv",access="pinned-source",
                               command="python3 -B "+IND+"graph/quiet.py --full")
                else:
                    entrance(c,cid)
                    c.cite(cid,"mathematical-proof","diameter induction and boundary pair bound",
                           IND+"ages/QUIET.md",repo="lcww1/turmite-field-atlas",rev=FIELD,
                           audit=IND+"ages/quiet.py",access="pinned-source",
                           command="python3 -B "+IND+"ages/quiet.py")
    for w in EXPANDING:
        module,mode = ("WestReads","west") if w=="LLRRLRLL" else ("SquareReads","squares")
        cid = c.add(w,"deep_reads","unbounded","ages and radii of nonzero first returns")
        c.lean(cid,LEAN,BASE+"applications/"+module+".lean",
               "TurmiteLean.Highways.Excursions."+w+"_reads","unbounded at arbitrarily late times outside every finite set",
               BASE+"applications/"+module+".txt","python3 -B "+BASE+"expansions.py "+mode)


def entrance(c,cid):
    for src,audit in (("entrance/reach.cpp","entrance/r5.csv"),("lines/lines.cpp","lines/lines.csv")):
        c.cite(cid,"exhaustive-search","last-entry search at r=5",IND+src,
               repo="lcww1/turmite-field-atlas",rev=FIELD,audit=IND+audit,access="pinned-source",
               command="python3 -B "+IND+"entrance/verify.py --full")
