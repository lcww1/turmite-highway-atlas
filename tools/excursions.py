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
CUT_REV = "147e2eec8321b9fa45142febbe35d222470864c1"
PARITY_REV = "2779a226f0f28e9bf6b8808dbb653abec9602576"
BASE = "studies/return-excursions/"
SUPPLY_REV = "8b3bad8f5ebdf4bbe2e66519284086d2a0e702f8"
SUPPLY_LEAN = "c04afa13fc5f8e907878cbaa4b2f49c402aeba80"
SUPPLY = "data/sweep/cap-seven.csv"
CAP_KEYS = ("last_entry_sites", "columns", "rows", "window", "old_sites", "exact_radius_intervals",
            "period_factor", "fresh_entries", "excess_prefix", "renewals_per_column_floor",
            "renewal_window", "renewals_in_gap", "pre_entry_links", "pre_entry_boundary_links",
            "long_lifetime_min", "long_per_column_max", "short_per_13_min", "at_min_period_max",
            "prior_pairs", "next_cut_exits", "second_cut_exits",
            "two_gap_min", "two_gap_stock16_min", "three_gap_min", "four_gap_min",
            "peak6_read_offset_min", "pair_max_lifetime", "stock16_one_per_2_min",
            "stock16_short2_per_13_min", "stock16_at_floor_exact2_per_13_min", "exact2_per_column_max")
EXPANDING = ("LLLLLRLL", "LLLLRLLL", "LRRRLLLR", "LLRRLRLL")


def conditional():
    if sha256((ROOT / SUPPLY).read_bytes()).hexdigest() != "32f76aec7d814ffcd08a6f431007d5480d7989ef507d73dad09e58ebbaa8e9db":
        raise ValueError("Review the pinned cap-seven tests")
    data, = read(SUPPLY)
    return data


def bounds():
    if sha256((ROOT / FILE).read_bytes()).hexdigest() != "393c1f1ff0d6dbcc1c5774f549a3b0f1711c784e27fd94abf8304acabf9250cd":
        raise ValueError("Review the pinned excursion study")
    rows = read(FILE)
    # Keep the pinned field study intact and apply the later atlas extension.
    fresh = "data/open-problems/research/fresh.csv"
    if sha256((ROOT / fresh).read_bytes()).hexdigest() != "886f87aacd270d9aa81a9a2c906cc4c85f3684a3b0a346a68777cccbf2c0a9e0":
        raise ValueError("Review the LLRRL extension")
    reach = "data/open-problems/research/reach.csv"
    if sha256((ROOT / reach).read_bytes()).hexdigest() != "a52ea82e92077713769f11bf8a527644e72a53ecde43bc53292524f159d4d8fb":
        raise ValueError("Review the streamed LLRRL extension")
    last, extra = read(reach)[-2:]
    k = int(last["k"])
    if extra["k"] != "extension" or extra["returns"] != extra["trials"] or k != int(read(fresh)[-1]["k"]) + 1:
        raise ValueError("Incomplete final return level")
    for row in rows:
        if row["rule"] == "LLRRL":
            row.update(return_count=str(k), period_factor=str(4*k+2))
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
            if root == "LLRRL" and key == "period_factor":
                folder = "data/open-problems/research/"
                c.cite(cid,"derivation","26 returns across a fresh cut",folder+"reach.md")
                c.cite(cid,"exhaustive-search","streamed extensions through entry 26",
                       folder+"reach.cpp",audit=folder+"reach.csv",
                       command="c++ -std=c++17 -O3 "+folder+"reach.cpp -o reach && ./reach 26")
                c.cite(cid,"derivation","previous return argument",folder+"fresh.md")
                c.cite(cid,"exhaustive-search","connected components through entry 25",
                       folder+"fresh.cpp",audit=folder+"fresh.csv",
                       command="c++ -std=c++17 -O3 "+folder+"fresh.cpp -o fresh && ./fresh 25")
                continue
            c.cite(cid,"derivation","bound from the indicated finite search",FILE,locator=r["line"])
            if root=="LRL" and key=="axis_span":
                folder = IND+"seven/renewal/upper/strips/"
                c.cite(cid,"exhaustive-search","seven rows cannot contain a tail of an unbounded walk",
                       folder+"README.md",repo="lcww1/turmite-field-atlas",rev=SUPPLY_REV,
                       audit=folder+"bands.csv",access="pinned-source",command="python3 -B "+folder+"verify.py --full")
                continue
            if root=="LRL" and key=="return_radius_limsup":
                cut(c,cid)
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
        if root=="LLRRL":
            for residue,minimum in [(0,212),(2,110)]:
                cid = c.add(w,"period_mod_"+str(residue),str(minimum),"period >=",
                            "if translating and P mod 4 = "+str(residue))
                c.cite(cid,"derivation","crossing count and displacement parity",
                       "data/open-problems/research/reach.md",basis=w+"/period_factor")
                if residue:
                    c.cite(cid,"derivation","diagonal span excludes equality for unit drift",
                           "data/open-problems/research/reach.md",basis=w+"/diagonal_span")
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
            add_supply(c,w,root)
            cid = c.add(w,"kernel_radius","4","nonzero first-return radius limsup >=")
            c.lean(cid,RADIUS_REV,KERNEL+"Applications.lean",
                   "TurmiteLean.Highways.Radius."+("LRL_four" if w==root else "LRL_powers"),
                   "arbitrarily late first returns outside any finite set",KERNEL+"axioms.txt",
                   "python3 -B "+KERNEL+"check.py")
            for radius,wait in ((5,280),(6,105850),(7,3636021)):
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
                elif radius==6:
                    entrance(c,cid)
                    c.cite(cid,"mathematical-proof","diameter induction and boundary pair bound",
                           IND+"ages/QUIET.md",repo="lcww1/turmite-field-atlas",rev=FIELD,
                           audit=IND+"ages/quiet.py",access="pinned-source",
                           command="python3 -B "+IND+"ages/quiet.py")
                else:
                    cut(c,cid)
                    for name,scope,audit in (("zigzag","boundary reversals and shifts","bounds.csv"),
                                             ("moving","signed charges across unit shifts","check.py")):
                        base = IND+"six/"+name+"/"
                        c.cite(cid,"mathematical-proof",scope,base+"README.md",
                               repo="lcww1/turmite-field-atlas",rev=CUT_REV,
                               audit=base+audit,access="pinned-source",
                               command="python3 -B "+IND+"six/verify.py")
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


def cut(c,cid):
    folder = IND+"six/"
    for name in ("potential","epochs"):
        c.cite(cid,"exhaustive-search","parity-constrained last entry at cap six",
               folder+name+".cpp",repo="lcww1/turmite-field-atlas",rev=CUT_REV,
               audit=folder+"r6.csv",access="pinned-source",
               command="python3 -B "+folder+"verify.py --full")
    c.cite(cid,"mathematical-proof","fresh bands and the arbitrary-window diameter",
           folder+"README.md",repo="lcww1/turmite-field-atlas",rev=CUT_REV,
           audit=folder+"bound.csv",access="pinned-source")
    c.lean(cid,PARITY_REV,KERNEL+"Cut.lean","TurmiteLean.Highways.Radius.cut_iff",
           "equivalence of constrained and general barriers only",KERNEL+"cut-axioms.txt",
           "python3 -B "+KERNEL+"check.py --quick")


def add_supply(c,word,root):
    record = conditional()
    short = "renewal/upper/short"
    blocks = short + "/blocks"
    geometry = short + "/beyond"
    terms = {
        "two_gap_min": ("nonzero first contacts in every two-gap block >=", blocks, "counts.csv"),
        "two_gap_stock16_min": ("nonzero first contacts in two gaps starting with 16 active sites >=", blocks, "counts.csv"),
        "three_gap_min": ("nonzero first contacts in every three-gap block >=", blocks, "counts.csv"),
        "four_gap_min": ("nonzero first contacts in every four-gap block >=", blocks, "counts.csv"),
        "peak6_read_offset_min": ("maximum incoming read offset in a gap reaching offset six >=", geometry, "jobs.csv"),
        "pair_max_lifetime": ("minimum lifetime among incoming reads in each pair of gaps <=", geometry, "jobs.csv"),
        "stock16_one_per_2_min": ("writes lasting one entrance per two columns on average >=", short, "counts.csv"),
        "stock16_short2_per_13_min": ("writes lasting one or two entrances per 13 columns on average >=", short, "counts.csv"),
        "stock16_at_floor_exact2_per_13_min": ("writes lasting exactly two entrances per 13 columns on average >=", short, "counts.csv"),
        "exact2_per_column_max": ("useful writes lasting exactly two entrances per column on average <=", short+"/charges", "bounds.csv"),
        "long_lifetime_min": ("number of last entrances defining long-lived useful writes >=", "renewal/upper", ""),
        "long_per_column_max": ("writes active across at least five entrances per column <=", "renewal/upper", ""),
        "short_per_13_min": ("useful writes crossing one to four entrances per 13 columns on average >=", "renewal/upper", ""),
        "at_min_period_max": ("mean useful replacements per column if P = 82D <=", short+"/charges", "bounds.csv"),
        "prior_pairs": ("vertical pairs of visits in the entrance column before final entry >=", "renewal/upper/charges", "bounds.csv"),
        "next_cut_exits": ("westward exits at the next cut before this final entrance >=", "renewal/upper/early", "one.csv"),
        "second_cut_exits": ("westward exits two cuts ahead before this final entrance >=", "renewal/upper/early", "two.csv"),
        "last_entry_sites": ("distinct earlier writes used after each distant last crossing >=", "renewal/upper/stock", "jobs.csv"),
        "columns": ("columns with reused sites >=", "columns", "masks.csv"),
        "rows": ("rows with reused sites >=", "", "masks.csv"),
        "window": ("late departure window for ten earlier writes", "clock", "totals.csv"),
        "old_sites": ("earlier writes used in each 832 late departures >=", "clock", "totals.csv"),
        "exact_radius_intervals": ("consecutive late crossing intervals forcing radius exactly seven", "columns", "masks.csv"),
        "period_factor": ("period per maximum absolute drift component >=", "renewal/slab/entries20", "counts.csv"),
        "fresh_entries": ("completed excursions before a sufficiently distant final entrance >=", "renewal/slab/entries20", "counts.csv"),
        "excess_prefix": ("within this many gaps, a prefix consumes more than seven active sites per gap on average", "renewal", "jobs.csv"),
        "renewals_per_column_floor": ("required mean useful writes per column >= this base plus 1/13", "renewal", "summary.csv"),
        "renewal_window": ("consecutive gaps forcing a supply of at least eight in one gap", "renewal", "jobs.csv"),
        "renewals_in_gap": ("useful writes in some gap among every 366 consecutive gaps >=", "renewal", "jobs.csv"),
        "pre_entry_links": ("nonzero first contacts supplied by earlier excursions before the final entrance >=", "renewal/slab/links", "counts.csv"),
        "pre_entry_boundary_links": ("such earlier contacts in the first column alone >=", "renewal/slab/links", "counts.csv"),
    }
    for key in CAP_KEYS:
        label, part, audit = terms[key]
        scope = "if all sufficiently late nonzero first returns have radius at most seven, projected modulo three"
        if key.startswith("stock16_"):
            scope += " and every late entrance has exactly 16 active sites"
        if key == "stock16_at_floor_exact2_per_13_min":
            scope += " and 13U = 92D"
        if key == "two_gap_stock16_min":
            scope += " and the starting entrance has exactly 16 active sites"
        cid = c.add(word,"cap7_"+key,record[key],label,scope)
        if word != root:
            c.cite(cid,"repetition","positions and projected colours agree",SUPPLY,
                   basis=root+"/cap7_"+key,locator=2)
            continue
        folder = IND+"seven/"+(part+"/" if part else "")
        c.cite(cid,"derivation","conditional bound only",SUPPLY,locator=2)
        if part == "renewal/upper":
            c.cite(cid,"derivation","shared untouched interval and six admissible rows per column",
                   folder+"README.md",repo="lcww1/turmite-field-atlas",rev=SUPPLY_REV,
                   access="pinned-source",basis=root+"/cap7_columns")
            if key=="short_per_13_min":
                c.cite(cid,"derivation","subtract the long-lived contribution from the period minimum",
                       SUPPLY,locator=2,basis=root+"/cap7_renewals_per_column_floor")
            for name in (["six_long_from_reuse","short_rate"] if key=="short_per_13_min"
                         else ["six_long_from_reuse"]):
                c.lean(cid,SUPPLY_LEAN,KERNEL+"Lifetime.lean","TurmiteLean.Highways.Radius."+name,
                       "conditional lifetime theorem with explicit hypotheses",KERNEL+"lifetime-axioms.txt",
                       "python3 -B "+KERNEL+"check.py --quick")
            continue
        implications = {
            "at_min_period_max": ("charge_limit",),
            "stock16_one_per_2_min": ("block_split", "consecutive_one", "sum_pairs"),
            "stock16_short2_per_13_min": ("waiting_room", "two_credit", "sum_credit", "short_rates"),
            "stock16_at_floor_exact2_per_13_min": ("block_split", "short_rates"),
            "pair_max_lifetime": ("deep_short", "after_low", "peak_pairs", "weighted_short"),
        }
        for name in implications.get(key, ()):
            c.lean(cid,SUPPLY_LEAN,KERNEL+"ShortLife.lean","TurmiteLean.Highways.Radius."+name,
                   "conditional counting implication with external numerical premises",
                   KERNEL+"shortlife-axioms.txt","python3 -B "+KERNEL+"check.py --quick")
        if key.startswith("stock16_"):
            for premise in ("last_entry_sites","two_gap_stock16_min","renewals_per_column_floor"):
                c.cite(cid,"derivation","stock and consumption constraints",SUPPLY,locator=2,
                       basis=root+"/cap7_"+premise)
        if key=="exact2_per_column_max":
            c.cite(cid,"derivation","each lifetime-two write occupies one odd offset",
                   folder+"README.md",repo="lcww1/turmite-field-atlas",rev=SUPPLY_REV,
                   access="pinned-source",command="python3 -B "+folder+"verify.py")
            continue
        if key=="at_min_period_max":
            for name in ("column_zeros",):
                c.lean(cid,SUPPLY_LEAN,KERNEL+"Ceiling.lean","TurmiteLean.Highways.Radius."+name,
                       "pair counts and period arithmetic with external costs",KERNEL+"ceiling-axioms.txt",
                       "python3 -B "+KERNEL+"check.py --quick")
        c.cite(cid,"exhaustive-search","external computations and supporting argument",
               folder+"README.md",repo="lcww1/turmite-field-atlas",rev=SUPPLY_REV,
               audit=folder+audit,access="pinned-source",command="python3 -B "+folder+"verify.py --full")
        if key=="exact_radius_intervals":
            cut(c,cid)
            c.lean(cid,SUPPLY_LEAN,KERNEL+"Supply.lean","TurmiteLean.Highways.Radius.eleven",
                   "overlap implication with both numerical premises explicit",KERNEL+"supply-axioms.txt",
                   "python3 -B "+KERNEL+"check.py --quick")
        if part == "renewal":
            for module, name, description in (
                    ("Renew", "balance", "active site accounting"),
                    ("Prefix", "prefix_survives", "survival of a feasible prefix given the numerical hypotheses"),
                    ("Budget", "period_replacement", "conversion of prefix costs to the conditional period rate")
                    if key == "renewals_per_column_floor" else
                    ("Budget", "frequent_replacement", "stock floor and prefix excess imply a finite replacement window")):
                c.lean(cid,SUPPLY_LEAN,KERNEL+module+".lean","TurmiteLean.Highways.Radius."+name,
                       description,KERNEL+"renewal-axioms.txt","python3 -B "+KERNEL+"check.py --quick")
            if key in ("renewal_window", "renewals_in_gap"):
                c.cite(cid,"derivation","stock floor of sixteen",SUPPLY,locator=2,basis=root+"/cap7_last_entry_sites")
                c.cite(cid,"derivation","geometric bound of 36 surviving writes after reaching offset six",
                       folder+"pressure/README.md",repo="lcww1/turmite-field-atlas",rev=SUPPLY_REV,
                       access="pinned-source",command="python3 -B "+folder+"pressure/verify.py --full")
