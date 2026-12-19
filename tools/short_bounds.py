"""Short-word tests, with separate records for finite evidence and formal results."""
from hashlib import sha256
from coverage_summary import ROOT, read

FILE = "data/sweep/short-powers.csv"
LEAN_REV = "2f9e597075ba7234190c3e9b0aa0c8505f4b1632"
FIELD_REV = "09baea6f83c2f6d53227904054b888265262aeba"
ROOTS = ("LRL", "LRR", "LRLL", "LRRR")
SLOW = ("LLLRR", "LLRRL", "LLRRR", "LRRLL", "LRRRL")
WORDS = ROOTS + SLOW + tuple(w * 2 for w in ROOTS)
CAP = 2**34


def observations():
    if sha256((ROOT / FILE).read_bytes()).hexdigest() != "7b024c705a6e78faad521775db2e8602dc8ede87ad8cad675c39606af0288208":
        raise ValueError("Review the Field Atlas scan revision")
    data = {(r["rule"], r["run"]): (i, r) for i, r in enumerate(read(FILE), 2)}
    for w in ROOTS + SLOW:
        for kind in (("blank", "deep", "tail") if w in ROOTS else ("blank",)):
            _, row = data[w, kind]
            cap = 2**22 if kind == "tail" else CAP
            assert int(row["period_cap"]) == cap and int(row["stop"]) == int(row["start"]) + cap + 128
            assert row["matches_128"] == "0" and int(row["max_match"]) < 128
    for w, period in (("LLR", 18), ("LLLR", 52)):
        assert int(data[w, "blank"][1]["first_match"]) == period
    return data


def add_claims(c):
    data = observations()
    base = "studies/short-powers/"
    check = "python3 -B " + base + "check.py"
    folder = "data/short-sweep/short-powers/"
    for w in WORDS:
        root = w if w in ROOTS + SLOW else w[:len(w)//2]
        cid = c.add(w, "kernel_bound", "65536", "onset + period >",
                    "if the head path translates with positive period")
        decl = "lower_bound" if root == w else "power_lower_bound"
        c.lean(cid, LEAN_REV, base + "Results.lean", "TurmiteLean.Highways.Short." + decl,
               "finite bound from blank", base + "axioms.txt", check)
        for kind in (("blank", "deep") if root in ROOTS else ("blank",)):
            line, r = data[root, kind]
            name = kind + "_bound"
            condition = "if translating with 1 <= P <= " + str(CAP)
            if kind == "deep":
                condition += ", using retained " + root + " checkpoint " + r["start"]
            cid = c.add(w, name, str(int(r["stop"]) - 128), "onset + period >", condition)
            if root != w:
                c.cite(cid, "repetition", "same path and onset", FILE, basis=root + "/" + name, locator=line)
                c.lean(cid, LEAN_REV, base + "Power.lean", "TurmiteLean.Highways.Short.same_translation",
                       "exact power transfer only", base + "axioms.txt", check)
                continue
            c.cite(cid, "finite-scan", "last 128 directed moves", FILE, locator=line)
            c.cite(cid, "replay", "external " + kind + " scan", folder + "probe.cpp",
                   repo="lcww1/turmite-field-atlas", rev=FIELD_REV, access="pinned-source",
                   audit=folder + "records/" + w + "." + kind,
                   command="python3 -B " + folder + "verify.py " +
                           ("--regenerate " + w if kind == "deep" else "--prefixes"))
            c.lean(cid, LEAN_REV, base + "Suffix.lean", "TurmiteLean.Highways.Short.onset",
                   "implication from the external mismatch test", base + "axioms.txt", check)
