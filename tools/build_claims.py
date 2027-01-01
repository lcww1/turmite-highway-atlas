"""Generate claim-specific evidence and the corresponding Markdown rule-card sections."""
import argparse
import csv
from collections import defaultdict
from functools import lru_cache
from hashlib import sha256
import io
import json
from pathlib import Path

from compact_periods import LONG, trace_link
from coverage_summary import ROOT, read, block

from build_coverage import EQUALITY_FAMILY, EQUALITY_REV, EQUALITY_WORDS
from build_coverage import HOMING_FAMILY, HOMING_REV, HOMING_WORDS
from build_coverage import FACE_WORDS, FACE_FAMILY, FACE_REV
from build_coverage import SHORT_EXCLUSIONS, LOG_WORDS, LOG_REV, DELAYED_REV, LOG_FAMILY
from build_coverage import EDGE_WORD, EDGE_REV, EDGE_FAMILY
from short_bounds import add_claims, WORDS
from excursions import add_excursions

MILLER = "281f753996d91165139c4d9750fe4defdf0fe660"
MIRROR = "9b4d631c229ab18913abc1131300162fc13b6da5"
SHORT_LEAN = "daa78c05a96bcf2d696c5e1974a9f35bafd7d0d2"
SHORT_FIELD = "248f9e86d25cbeaa4a79e2341a9abdb4e4a0240b"
SHORT_DIR = "studies/short-exclusions/"
LEAN = "lcww1/turmite-lean"
ATLAS = "lcww1/turmite-highway-atlas"
PREFIX = "2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393"
COVERAGE = "e9352f3a74b5a93beb9fddc16df1a159bd3a9af3"
EXIT = "311e11f12348f532ba13474dce2472d72ba96df5"
PAIRED = "748bb014b8eb3cdbd3dcae10b881fa91584897d8"
TRIANGLE = "c4ed13bae311e7c92715c306a3c8eda235ba4492"
STUDY = "studies/coverage/"
HWY = "TurmiteLean/Highways/"
DEEP = "studies/short-sweep/exit/"
LATE = "LRRLRLLR"
CLOCKS = ("path", "pose", "read")
CLAIMS = "claim_id subject start observable assertion value assumptions".split()
EVIDENCE = ("claim_id method scope basis_claim_id repo commit path locator declaration "
            "sha256 command audit_path availability").split()


@lru_cache(maxsize=None)
def digest(path):
    return sha256((ROOT / path).read_bytes()).hexdigest()


def table(columns, records):
    output = io.StringIO(newline="")
    writer = csv.writer(output, lineterminator="\n")
    writer.writerow(columns)
    writer.writerows(records)
    return output.getvalue()


class Catalogue:
    def __init__(self):
        self.claims = {}
        self.records = []

    def add(self, word, key, value, assertion="equals", condition="", start="blank"):
        cid = word + "/" + key
        if cid in self.claims:
            raise ValueError("Duplicate claim " + cid)
        self.claims[cid] = [cid, word, start, key, assertion, value, condition]
        return cid

    def cite(self, cid, method, scope, path, *, locator="", basis="", repo=ATLAS, rev="",
             decl="", command="", audit="", access="included", checksum=""):
        if repo == ATLAS and not rev:
            checksum = digest(path)
            if audit:
                digest(audit)
        elif not rev:
            raise ValueError("Missing revision for " + path)
        self.records.append([cid, method, scope, basis, repo, rev, path, locator, decl,
                             checksum, command, audit, access])

    def lean(self, cid, rev, path, declaration, scope, audit="", command="", locator=""):
        self.cite(cid, "lean", scope, path, repo=LEAN, rev=rev, decl=declaration,
                  command=command, audit=audit, access="pinned-source", locator=locator)

    def validate(self):
        if set(self.claims) != {r[0] for r in self.records}:
            raise ValueError("Evidence without a claim or claim without evidence")
        for row in self.records:
            cid, method, _, basis = row[:4]
            if basis and (basis not in self.claims or basis == cid):
                raise ValueError(f"Bad dependency {cid} -> {basis}")
            if method == "lean" and not row[EVIDENCE.index("declaration")]:
                raise ValueError("Missing declaration " + cid)


def plate(c, r, cid, proofs):
    word, base = r["rule"], r["trace_rule"]
    command = "./replay " + " ".join(r[k] for k in ("rule", "least_period", "dx", "dy", "full_onset"))
    trace, _ = trace_link(base)
    if word in LONG:
        command = f"python3 tools/verify_{LONG[word]['sheet']}.py"
    least = c.add(word, "least_period", r["least_period"])
    onsets = [c.add(word, k + "_onset", r[name + "_onset"])
              for k, name in zip(CLOCKS, ("path", "pose", "full"))]
    for claim in [cid, least, *onsets]:
        c.cite(claim, "replay", "blank and future rays" if word not in LONG else "long-period sheet",
               trace, command=command, locator=base)
    twelve = r["proof"].startswith("Late twelve ·")
    if twelve or r["prior_status"] == "Priority unassessed":
        folder = "late-twelve" if twelve else "frontier"
        if r["proof"].startswith("Radeon twelve ·"):
            folder = "radeon-twelve"
        elif r["proof"].startswith("Radeon ten ·"):
            folder = "radeon-ten"
        options = f"--{folder} " if folder != "frontier" else ""
        for claim in [cid, least, *onsets]:
            c.cite(claim, "independent-replay", "forward walk from blank and translated tape",
                   f"data/{folder}/independent.json", locator=word,
                   command=f"python3 tools/replay_frontier.py ./replay ./check_window {options}{word}")
        c.cite(cid, "independent-replay", "numerical entrance at full onset",
               f"data/{folder}/entries.csv", locator=word,
               command=f"python3 tools/replay_frontier.py ./replay ./check_window {options}{word}")
        c.cite(cid, "lean", "propagation conditional on measured blank entrance",
               f"data/frontier/lean/Cases/{word}.lean",
               decl=f"TurmiteLean.Highways.Frontier.{word}.blank_if_entry",
               command=f"cd data/frontier/lean && lake build Cases.{word}",
               audit=("data/frontier/hundred-billion/axioms.txt"
                      if r["source_label"] == "Frontier search · Hundred billion" else
                      f"data/{folder}/axioms.txt" if folder != "frontier" else "data/frontier/lean/axioms.txt"))
    for key in dict.fromkeys([base, word]):
        for number, entry in proofs[key]:
            if word != key and entry["kind"] != "Prefix theorem":
                continue
            c.cite(cid, "certificate", entry["kind"], "data/proof-records.json",
                   locator=f"item {number}", decl=entry.get("declaration", ""),
                   basis=base + "/highway" if word != base else "")
    if base != word and not word.startswith(base):
        raise ValueError(f"Invalid prefix for {word}")
    if "Prefix theorem" in r["proof"]:
        decl = "TurmiteLean.Highways.Atlas." + base
        for claim, scope in [(cid, "Entry.blank_highway"), (least, "Entry.period_dvd")]:
            c.lean(claim, PREFIX, HWY + "Atlas.lean", decl, scope + " for every suffix",
                   command="lake build TurmiteLean.Highways.Atlas", locator=base)
        c.cite(cid, "axiom-audit", "prefix entry", "studies/verification/prefix-axioms.txt",
               repo=LEAN, rev=COVERAGE, access="pinned-source", decl=decl,
               command="python3 studies/verification/check_prefix.py --all")
    if base == "LLRLLR":
        for claim, theorem in [(cid, "blank_highway"), (least, "period_multiple_of_eighteen"),
                               (onsets[0], "exact_path_onset"), (onsets[2], "exact_trace_onset")]:
            c.lean(claim, PREFIX, HWY + "LLRLLR.lean", "TurmiteLean.Highways.LLRLLR." + theorem,
                   "every suffix from blank", command="lake build TurmiteLean.Highways.LLRLLR")
    if word in ("LLR", "LLRLLR"):
        for claim in [cid, least, *onsets]:
            c.cite(claim, "independent-replay", "sparse board from blank", "tools/verify_two.py",
                   command="python3 tools/verify_two.py .")
    return card(r, command, trace)


def card(r, command, trace):
    word, base = r["rule"], r["trace_rule"]
    lines = ["## Check the evidence", "",
             f"Find `{word}/highway`, `{word}/least_period` and the three onset claims by "
             f"[looking up](../../VERIFICATION.md#look-up-a-claim) `{word}` in the evidence tables.", "",
             f"`python3 tools/evidence.py {word}`", ""]
    if word in LONG:
        lines.append(f"[Long-period evidence](../../{trace}) · [Sheet checks](../../tools/verify_{LONG[word]['sheet']}.py)")
    else:
        lines.append(f"[Blank replay](../../tools/replay.cpp) · [Forward-ray check](../../tools/walker.hpp) · "
                     f"[Period trace](../../{trace}) · [Build instructions](../../VERIFICATION.md#literal-replay)")
    lines.extend(["", "```sh", command, "```"])
    if "Prefix theorem" in r["proof"]:
        lines.extend(["", f"[Lean entry for `{base}`](https://github.com/{LEAN}/blob/{PREFIX}/{HWY}Atlas.lean) "
                      f"covers every suffix, including the empty one. It certifies the translating tail and its least period. "
                      f"[Axiom audit](https://github.com/{LEAN}/blob/{COVERAGE}/studies/verification/prefix-axioms.txt)"])
        if base == "LLRLLR":
            lines.extend(["", f"[Exact path and read onsets](https://github.com/{LEAN}/blob/{PREFIX}/{HWY}LLRLLR.lean) "
                          "also have Lean proofs. The replay checks the intermediate pose onset."])
    elif "East-frontier" in r["proof"]:
        lines.extend(["", "The [archived record](../../data/proof-records.json) names the Lean declaration "
                      "and source digest. The replay above provides the executable check in this checkout."])
    if word != base:
        lines.extend(["", f"The shared trace records old symbols. Compute each write modulo {len(word)} for this literal word."])
    path = ROOT / r["page"]
    text = path.read_text()
    if "<!-- claim-evidence -->" not in text:
        text = text.rstrip() + "\n\n<!-- claim-evidence -->\n<!-- /claim-evidence -->\n"
    return block(text, "claim-evidence", "\n".join(lines))


def proof_source(c, cid, module, theorem, scope):
    c.lean(cid, COVERAGE, STUDY + HWY + module + ".lean", "TurmiteLean.Highways." + theorem,
           scope, STUDY + "axioms.txt", "cd studies/coverage && lake build TurmiteLean.Highways." + module.replace("/", "."))


def mirror_evidence(c, cid, theorem, scope, upstream):
    c.cite(cid, "lean", "Josh Miller (Wander), RRRLL from any finite start", "Growth.lean",
           repo="josh150/rrrll-finite-starts", rev=MILLER, decl="RRRLL." + upstream,
           command="lake exe cache get && sh replay.sh", audit="verification/replay.log", access="pinned-source")
    c.lean(cid, MIRROR, "studies/lllrr/MillerMirror.lean", "TurmiteLean.Highways.MillerMirror." + theorem,
           scope, "studies/lllrr/axioms.txt", "python3 -B studies/lllrr/check.py")


def log_proof(c, cid, w, returns=False):
    folder = "studies/logarithmic/"
    c.lean(cid, LOG_REV, folder + ("ReturnLedger.lean" if returns else "Ledger.lean"),
           LOG_WORDS[w]["first_returns" if returns else "growth"],
           "arbitrarily late, outside every finite set" if returns else "literal from blank, north",
           folder + ("return-axioms.txt" if returns else "axioms.txt"), "python3 -B " + folder + "check.py")


def log_claims(c, w):
    # The reflection result for LLLRR already states a stronger finite-seed
    # radius bound and the same blank return claim. Keep both original IDs.
    key = "blank_radius_order" if w == "LLLRR" else "radius_order"
    growth = c.add(w, key, "Theta(log T)", "maximum coordinate distance through T")
    deep = w + "/deep_reads" if w == "LLLRR" else c.add(
        w, "deep_reads", "unbounded", "ages and radii of nonzero first returns")
    log_proof(c, growth, w)
    log_proof(c, deep, w, returns=True)

    # The word begins at index zero. No rotation or primitive reduction.
    *runs, suffix = w.split("RR")
    extras = [len(run) - 3 for run in runs]
    args = f"b=true k={extras[0]} ks={extras[1:]} t={len(suffix)}"
    for key, value, assertion, field in (
        ("radius_order", "Theta(log T)", "maximum coordinate distance through T", "logarithmic"),
        ("recurring_site", "exists", "some fixed site is visited arbitrarily late", "recurs"),
        ("deep_reads", "unbounded", "ages and radii of nonzero first returns", "returns"),
        ("excluded", "logarithmic radius for finite seeds (Lean)", "no translated tail", "exclusion"),
    ):
        if w == "LLLRR" and key in ("radius_order", "recurring_site"):
            cid = w + "/" + key
        else:
            cid = c.add(w, "seeded_" + key, value, assertion, start="any valid finite seed, any pose")
        c.lean(cid, DELAYED_REV, "studies/delayed/Family.lean",
               "TurmiteLean.Highways.Delayed.finite_start", "any valid finite seed and pose",
               "studies/delayed/axioms.txt", "python3 -B studies/delayed/check.py",
               locator=args + " Growth." + field)


def exclusions(c, row, cid, roster, extras):
    w, basis = row["rule"], row["proof_basis"]
    family = row["exclusion"]
    if w != basis:
        c.cite(cid, "repetition", "same path", "coverage-notes.html", basis=basis + "/excluded")
        return
    if family == EQUALITY_FAMILY:
        folder = "studies/face-parity/equality/"
        c.lean(cid, EQUALITY_REV, folder + "BoundaryCases.lean", EQUALITY_WORDS[w]["theorem"],
               "blank north, no nonzero translated tail of positions at θ = 1", folder + "axioms.txt",
               "python3 -B " + folder + "replay.py ../homing-ants")
        c.cite(cid, "lean", "Josh Miller (Wander), general table bound on time in uncharged rooms",
               "proof/AllFollow.lean", repo="josh150/homing-ants", rev="676973e9749ace20fe60731800acd8915ff425cd",
               decl="WordAnt.All.time_le_paid", command="sh replay.sh", audit="verification/replay.log",
               access="pinned-source", locator="right rooms on the mirror " + EQUALITY_WORDS[w]["mirror"])
    elif family == HOMING_FAMILY:
        folder = "studies/face-parity/atlas/"
        c.lean(cid, HOMING_REV, folder + "AtlasLiteral.lean", HOMING_WORDS[w]["theorem"],
               "blank north, no nonzero translated tail of positions", folder + "axioms.txt",
               "python3 -B " + folder + "check.py ../homing-ants")
        c.cite(cid, "lean", "Josh Miller (Wander), logarithmic room bound used by the transfer",
               "Solution.lean", repo="josh150/homing-ants", rev="676973e9749ace20fe60731800acd8915ff425cd",
               decl="WordAnt.distance_upper", command="sh replay.sh", audit="verification/replay.log",
               access="pinned-source", locator="left side, " + HOMING_WORDS[w]["mirror"])
    elif family == FACE_FAMILY:
        proof = FACE_WORDS[w]
        frequency = c.add(w, "home_frequency", "1/" + proof["rate"],
                          "minimum fraction of pre-turn ticks in the starting room for every nonempty prefix")
        for claim in (cid, frequency):
            c.lean(claim, FACE_REV, HWY + "FaceParity/" + proof["module"] + ".lean",
                   proof["theorem"], "blank, north, left room and reflected right room",
                   "studies/face-parity/axioms.txt", "python3 -B studies/face-parity/check.py")
    elif family == LOG_FAMILY:
        log_proof(c, cid, w)
    elif w == EDGE_WORD:
        assert family == EDGE_FAMILY
        folder = "studies/four-edges/"
        c.cite(cid, "blank-replay", "compiled Lean from blank through move 99999040109",
               folder + "Blank.lean", repo=LEAN, rev=EDGE_REV,
               audit=folder + "run-verified/computed.txt",
               command="cd studies/four-edges && python3 -B check.py --full", access="pinned-source")
        c.lean(cid, EDGE_REV, folder + "Conclusions.lean",
               "TurmiteLean.Highways.Islands.Edge.Direct.no_highway",
               "conditional on Direct.test 4886402482 = true",
               folder + "axioms.txt", "cd studies/four-edges && python3 -B check.py")
    elif family == "four-cell square":
        c.cite(cid, "elementary", "all turns left", "coverage-notes.html")
    elif family == "even cyclic runs":
        c.cite(cid, "paired-returns", "cyclic even runs", "coverage-notes.html",
               locator="Gale et al., sections 4-5")
        if all(w[j] == w[j + 1] for j in range(0, len(w), 2)):
            c.lean(cid, PAIRED, HWY + "PairedReturns.lean", "TurmiteLean.Highways.PairAligned.no_translated_tail",
                   "pair-aligned from index zero", command="lake build TurmiteLean.Highways.PairedReturns")
    elif w in SHORT_EXCLUSIONS:
        assert family == SHORT_EXCLUSIONS[w]
        if w == "LLLRR":
            mirror_evidence(c, cid, "blank_exclusion", "literal from blank by reflection", "no_highway")
            deep = c.add(w, "deep_reads", "unbounded", "ages and radii of nonzero first returns")
            mirror_evidence(c, deep, "blank_returns", "arbitrarily late, outside every finite set", "no_highway")
            growth = c.add(w, "radius_order", "Theta(log T)", "maximum coordinate distance through T",
                           start="any valid finite seed, any pose")
            mirror_evidence(c, growth, "logarithmic", "exact reflected radius", "order")
            site = c.add(w, "recurring_site", "exists", "some fixed site is visited arbitrarily late",
                         start="any valid finite seed, any pose")
            mirror_evidence(c, site, "recurring_site", "site unspecified", "some_site_forever")
        elif w == "LRLRRR":
            folder = "data/short-sweep/exclusions/"
            c.cite(cid, "blank-replay", "full entrance and exterior at move 12676478447",
                   folder + "audit.cpp", repo="lcww1/turmite-field-atlas", rev=SHORT_FIELD,
                   audit=folder + "audit.txt", command="python3 -B " + folder + "verify.py --full",
                   access="pinned-source")
            folder = SHORT_DIR + "sweeper/"
            c.lean(cid, SHORT_LEAN, folder + "Exclusion.lean", "Sweeper.blank_if_entry",
                   "conditional on the externally checked entrance", folder + "axioms.txt",
                   "python3 -B " + folder + "check.py")
        elif w == "LLRRLRLL":
            folder = SHORT_DIR + "west/"
            c.lean(cid, SHORT_LEAN, folder + "Conclusion.lean",
                   "TurmiteLean.Highways.GrowingStrips.West.from_blank",
                   "literal from blank", folder + "axioms.txt", "python3 -B " + folder + "check.py")
        else:
            module = {"LLLLLRLL": "A", "LLLLRLLL": "B", "LRRRLLLR": "C"}[w]
            folder = SHORT_DIR + "squares/"
            c.lean(cid, SHORT_LEAN, folder + module + ".lean", "StripMotion." + w + ".no_highway",
                   "literal from blank", folder + "axioms.txt", "cd " + folder + " && lake build " + module)
    elif family.startswith("expanding square"):
        c.cite(cid, "strip-induction", "see individual induction and hypotheses", "data/sweep/README.md",
               locator=basis)
    elif family.startswith("expanding "):
        c.cite(cid, "integer-schedule", "expansion from blank", "data/sweep/advance/validated.csv",
               locator=w, command="python3 -B tools/sweep_advance.py")
        folder = "data/short-sweep/prefix/"
        c.cite(cid, "schedule-check", "integer schedule and checker",
               folder + "output/polygons/" + w + ".json", repo="lcww1/turmite-field-atlas",
               rev="4cd95bac23cceff39930fbfdaf13c739da95187b", audit=folder + "source/verify_poly.py",
               access="pinned-source")
        if w == "LLRLRRLLL":
            folder = "studies/short-sweep/advance/triangle/"
            c.lean(cid, TRIANGLE, folder + "Results.lean", "StripMotion.Triangle.noTranslation",
                   "literal from blank", folder + "checks/Results.log")
    else:
        for src in roster[w]:
            name = src["source"]
            c.cite(cid, "roster", family, "data/coverage/proofs/" + name, locator=src["source_line"] or w,
                   command="python3 tools/verify_exclusions.py", access="included-record")
            if name.startswith("atlas-growth"):
                proof_source(c, cid, "GrowingStrips/Witnesses/" + w, "GrowingStrips.Witness." + w + ".family",
                             "apply GrowingStrips.Family.noHighway")
            elif name.startswith("east-atlas"):
                if src["receipt_or_batch"] == "shared_fifteen":
                    proof_source(c, cid, "LLRLL/EastAtlas/Cluster", "LLRLL.EastAtlas.Cluster.expanding", "literal member")
                else:
                    proof_source(c, cid, "LLRLL/EastAtlas", "LLRLL.EastAtlas.expanding_no_highway", "individual member")
            elif name.startswith("clock-squares"):
                proof_source(c, cid, "AtlasClockSquares", "AtlasClockSquares.square", "panel and opening agreement")
            elif name.startswith("square-search"):
                proof_source(c, cid, "AtlasSquareCaptures", "AtlasSquareCaptures.consequences", "capture and opening agreement")
            elif name.startswith("square-atlas"):
                proof_source(c, cid, "AtlasSquares", "SquareAtlas.catalogue_verified", "catalogue dynamics and member agreement")
            elif name.startswith("llrll-captures"):
                if w == "LLRLL":
                    proof_source(c, cid, "LLRLL/Geometry", "LLRLL.no_highway", "literal from blank")
                elif (w + w).index(w, 1) == 5 and w.startswith("LLRLL"):
                    c.cite(cid, "repetition", "same path", "coverage-notes.html", basis="LLRLL/excluded")
                else:
                    proof_source(c, cid, "LLRLL/Variant", "LLRLL.Variant.expanding_no_highway", "variant member")
            elif name.startswith(("east-complete", "east-residual")):
                c.cite(cid, "closure-digest", "archived receipt", "data/coverage/proofs/" + name,
                       locator=src["receipt_or_batch"], access="digest-only")
        if w == "LRLLLRRLRLL":
            proof_source(c, cid, w, w + ".literal_no_highway", "literal from blank")
        if w in extras:
            path, line, decl = extras[w]
            c.cite(cid, "archive", "recorded Lean and nanoda checks", "data/coverage/proofs/" + path,
                   locator=line, decl=decl, access="included-record")

def pilots(c):
    # A conditional theorem is not an unconditional proof of the approach.
    trace = "data/sweep/certificates.csv"
    r = next(r for r in read(trace) if r["rule"] == LATE)
    gate = c.add(LATE, "entrance", "3623949267461", "observed")
    c.cite(gate, "simulation", "measured approach", "data/short-sweep/replication/exit/README.md",
           repo="lcww1/turmite-field-atlas", rev="a82f3ce021d16c59711110e8c022f5f8f70f29ed",
           access="pinned-record")
    for key, value, name in [("least_period", r["period"], "least_translation"),
                             ("path_onset", r["path"], "exact_path"),
                             ("pose_onset", r["pose"], "exact_pose"),
                             ("read_onset", r["full"], "exact_event")]:
        cid = c.add(LATE, key, value, condition="Measured Gate at the entrance")
        c.cite(cid, "replay", "blank replay and certificate", trace, locator=LATE)
        c.cite(cid, "lean", "conditional on Gate", DEEP + "Results.lean", basis=gate,
               repo=LEAN, rev=EXIT, decl="TurmiteLean.Highways.Reserve.Early." + name,
               audit=DEEP + "upstream.log", command="bash build.sh NEW_DIRECTORY", access="pinned-source")

    folder = "data/family-24/period-812/"
    r = next(r for r in read(folder + "fixed11.csv") if r["order"] == "206")
    w = r["rule"]
    for key, field in zip(CLOCKS, ("path", "pose", "full")):
        cid = c.add(w, key + "_onset", r[field])
        c.cite(cid, "replay", "order 206 onset", folder + "fixed11.csv",
               locator="order 206", command="python3 tools/verify_period812.py")
    for key, field, decl in [("entrance", "certified_from", "transferred"),
                             ("least_period", "period", "least")]:
        cid = c.add(w, key, r[field])
        c.cite(cid, "lean", "order 206 witness from blank", folder + "Order206.lean",
               decl="Order206." + decl, command="See PERIOD812.md#reproduction",
               audit=folder + "Order206.txt")

    folder = "data/family-24/period-892/"
    for source in ("fixed12", "extras", "extend", "chain"):
        for r in read(folder + source + ".csv"):
            w = r["rule"]
            mod = (("Supply" if source == "extras" else "Order") + r["order"].zfill(3)
                   if "parent" not in r else "Carry" + r["n"] + "x" + r["parent"])
            scope = f"reference {r['n']}, order {r['order']}"
            for key, field in zip(CLOCKS, ("path", "pose", "full")):
                cid = c.add(w, key + "_onset", r[field])
                c.cite(cid, "replay", scope, folder + mod + "/window.csv",
                       locator=source + ".csv, " + scope, command="python3 tools/verify_period892.py --blank")
            for key, field, decl in [("entrance", "certified_from", "transferred"),
                                      ("least_period", "period", "least")]:
                cid = c.add(w, key, r[field])
                c.cite(cid, "lean", scope + " from blank", folder + mod + ".lean",
                       decl=mod + "." + decl, command="See PERIOD892.md#reproduction",
                       audit=folder + mod + ".txt")

    folder = "data/family-24/period-972/"
    for source in ("fixed13", "fourth", "branches"):
        for r in read(folder + source + ".csv"):
            w = r["rule"]
            mod = ("Ref13x" + r["order"].zfill(3) if source == "fixed13" else
                   "Shared15x265" if source == "fourth" else "Branch" + r["parent"])
            scope = f"reference {r['n']}, order {r['order']}"
            for key, field in zip(CLOCKS, ("path", "pose", "full")):
                cid = c.add(w, key + "_onset", r[field])
                c.cite(cid, "replay", scope, folder + mod + "/window.csv",
                       locator=source + ".csv, " + scope, command="python3 tools/verify_period972.py --blank")
            for key, field, decl in [("entrance", "certified_from", "transferred"),
                                      ("least_period", "period", "least")]:
                cid = c.add(w, key, r[field])
                c.cite(cid, "lean", scope + " from blank", folder + mod + ".lean",
                       decl=mod + "." + decl, command="See PERIOD972.md#reproduction",
                       audit=folder + mod + ".txt")

    # A transfer at reference fourteen reappears with a second certificate.
    earlier = {q["rule"] for q in read("data/family-24/period-892/extend.csv") if q["n"] == "14"}

    def study_claim(word, key, value):
        if word not in earlier:
            return c.add(word, key, value)
        cid = word + "/" + key
        if c.claims[cid] != [cid, word, "blank", key, "equals", value, ""]:
            raise ValueError("Conflicting results for the earlier transfer " + cid)
        return cid

    folder = "data/family-24/period-1052/"
    for source in ("fixed14", "fifth", "variant", "more180", "more181"):
        for r in read(folder + source + ".csv"):
            w = r["rule"]
            mod = ("Ref14x" + r["order"].zfill(3) if source == "fixed14" else
                   "Plus" + r["parent"] if source == "fifth" else
                   "Via" + r["order"] if source == "variant" else
                   "Case" + r["parent"] + "x" + r["source"][5:])
            scope = f"reference {r['n']}, order {r['order']}"
            for key, field in zip(CLOCKS, ("path", "pose", "full")):
                cid = study_claim(w, key + "_onset", r[field])
                c.cite(cid, "replay", scope, folder + mod + "/window.csv",
                       locator=source + ".csv, " + scope, command="python3 tools/verify_period1052.py --blank")
            for key, field, decl in [("entrance", "certified_from", "transferred"),
                                      ("least_period", "period", "least")]:
                cid = study_claim(w, key, r[field])
                c.cite(cid, "lean", scope + " from blank", folder + mod + ".lean",
                       decl=mod + "." + decl, command="See PERIOD1052.md#reproduction",
                       audit=folder + mod + ".txt")

    for r in read(folder + "competing.csv"):
        w = r["rule"]
        p = r["period"]
        scope = "Competing period " + p
        for key, field in zip(CLOCKS, ("path", "pose", "full")):
            cid = c.add(w, key + "_onset", r[field])
            c.cite(cid, "replay", scope, folder + "Block" + p + "/window.csv",
                   locator="competing.csv, period " + p, command="python3 tools/verify_period1052.py --blank")
        for key, field in [("entrance", "certified_from"), ("least_period", "period")]:
            cid = c.add(w, key, r[field])
            c.cite(cid, "lean", scope + " from blank", folder + "Competing.lean",
                   decl="Competing.exact" + p, command="See PERIOD1052.md#reproduction",
                   audit=folder + "Competing.txt")

    earlier = {q["rule"] for f in ("branches", "fourth") for q in read("data/family-24/period-972/" + f + ".csv")}
    folder = "data/family-24/period-1132/"
    for source in ("fixed15", "sixth", "extra"):
        for r in read(folder + source + ".csv"):
            w = r["rule"]
            mod = ("Ref15x" + r["order"].zfill(3) if source == "fixed15" else
                   "Extend" + r["source"][5:])
            scope = f"reference {r['n']}, order {r['order']}"
            for key, field in zip(CLOCKS, ("path", "pose", "full")):
                cid = study_claim(w, key + "_onset", r[field])
                c.cite(cid, "replay", scope, folder + mod + "/window.csv",
                       locator=source + ".csv, " + scope, command="python3 tools/verify_period1132.py --blank")
            for key, field, decl in [("entrance", "certified_from", "transferred"),
                                      ("least_period", "period", "least")]:
                cid = study_claim(w, key, r[field])
                c.cite(cid, "lean", scope + " from blank", folder + mod + ".lean",
                       decl=mod + "." + decl, command="See PERIOD1132.md#reproduction",
                       audit=folder + mod + ".txt")

    for r in read(folder + "competing.csv"):
        w = r["rule"]
        p = r["period"]
        scope = "Competing period " + p
        for key, field in zip(CLOCKS, ("path", "pose", "full")):
            cid = c.add(w, key + "_onset", r[field])
            c.cite(cid, "replay", scope, folder + "Rival" + p + "/window.csv",
                   locator="competing.csv, period " + p, command="python3 tools/verify_period1132.py --blank")
        for key, field in [("entrance", "certified_from"), ("least_period", "period")]:
            cid = c.add(w, key, r[field])
            c.cite(cid, "lean", scope + " from blank", folder + "Rival" + p + ".lean",
                   decl="Rival" + p + ".all", command="See PERIOD1132.md#reproduction",
                   audit=folder + "Rival" + p + ".txt")

    earlier = {q["rule"] for f in ("more180", "more181", "fifth", "variant")
               for q in read("data/family-24/period-1052/" + f + ".csv")}
    folder = "data/family-24/period-1212/"
    for source in ("fixed16", "seventh", "minimum"):
        for r in read(folder + source + ".csv"):
            w = r["rule"]
            mod = ("Ref16x" + r["order"].zfill(3) if source == "fixed16" else
                   "Next" + r["source"][5:])
            scope = f"reference {r['n']}, order {r['order']}"
            for key, field in zip(CLOCKS, ("path", "pose", "full")):
                cid = study_claim(w, key + "_onset", r[field])
                c.cite(cid, "replay", scope, folder + mod + "/window.csv",
                       locator=source + ".csv, " + scope, command="python3 tools/verify_period1212.py --blank")
            for key, field, decl in [("entrance", "certified_from", "transferred"),
                                      ("least_period", "period", "least")]:
                cid = study_claim(w, key, r[field])
                c.cite(cid, "lean", scope + " from blank", folder + mod + ".lean",
                       decl=mod + "." + decl, command="See PERIOD1212.md#reproduction",
                       audit=folder + mod + ".txt")

    earlier = {q["rule"] for period, names in
               (("1132", ("sixth", "extra")), ("1212", ("fixed16", "minimum")))
               for f in names for q in read("data/family-24/period-" + period + "/" + f + ".csv")}
    folder = "data/family-24/period-1292/"
    for source in ("fixed17", "eighth", "group", "extra"):
        for r in read(folder + source + ".csv"):
            w = r["rule"]
            mod = ("Ref17x" + r["order"].zfill(3) if source == "fixed17" else
                   ("Nineteen" if source == "eighth" else "Meet") + r["source"][5:])
            scope = f"reference {r['n']}, order {r['order']}"
            for key, field in zip(CLOCKS, ("path", "pose", "full")):
                cid = study_claim(w, key + "_onset", r[field])
                c.cite(cid, "replay", scope, folder + mod + "/window.csv",
                       locator=source + ".csv, " + scope, command="python3 tools/verify_period1292.py --blank")
            for key, field, decl in [("entrance", "certified_from", "transferred"),
                                      ("least_period", "period", "least")]:
                cid = study_claim(w, key, r[field])
                c.cite(cid, "lean", scope + " from blank", folder + mod + ".lean",
                       decl=mod + "." + decl, command="See PERIOD1292.md#reproduction",
                       audit=folder + mod + ".txt")

    file = "data/fixtures/p14784-near-miss/fixture.json"
    fixture = json.loads((ROOT / file).read_text())
    for key in ("first_wrong_read", "first_different_turn", "first_different_position"):
        cid = c.add(fixture["rule"], key, fixture["expected"][key], start="paired finite boards",
                    condition="offset from each recorded entry")
        c.cite(cid, "negative-control", "13 departures only", file,
               command="python3 data/fixtures/p14784-near-miss/verify.py --trace")


def products():
    c = Catalogue()
    data = read("data/coverage/rules.csv")
    atlas = {r["rule"]: r for r in read("data/highways.csv")}
    proofs, roster, extras = defaultdict(list), defaultdict(list), {}
    for index, item in enumerate(json.loads((ROOT / "data/proof-records.json").read_text()), 1):
        proofs[item["rule"]].append((index, item))
    for r in read("data/coverage/evidence/non-highway-roster.csv"):
        roster[r["rule"]].append(r)
    for path, key in [("remaining-squares/certification.csv", "atlas_rule"), ("phase-hunt/circuits.csv", "rule")]:
        for i, r in enumerate(read("data/coverage/proofs/" + path), 2):
            extras[r[key]] = path, i, r.get("theorem", "")
    cards = {}
    for number, r in enumerate(data, 2):
        w, status = r["rule"], r["status"]
        if status in ("report", "finite"):
            cid = c.add(w, "inventory", status, "recorded", "reviewed searches only")
            c.cite(cid, "inventory", "finite observations", "data/coverage/rules.csv", locator=number)
        elif status == "excluded":
            cid = c.add(w, "excluded", r["exclusion"], "no translated tail",
                        "Compiled Lean evaluation of Direct.test 4886402482 through move 99999040109"
                        if r["proof_basis"] == EDGE_WORD else
                        "External blank entrance at move 12676478447" if r["proof_basis"] == "LRLRRR" else "")
            exclusions(c, r, cid, roster, extras)
            if w in LOG_WORDS:
                log_claims(c, w)
        else:
            cid = c.add(w, "highway", " ".join(r[k] for k in ("period", "dx", "dy")), "period dx dy")
            if status == "atlas":
                entry = atlas[w]
                cards[entry["page"]] = plate(c, entry, cid, proofs)
            if status == "repetition":
                c.cite(cid, "repetition", "head path only", "coverage-notes.html",
                       basis=r["proof_basis"] + "/highway")
            if status == "external" and not r["mc_certificate_line"]:
                c.cite(cid, "external-certificate", "field study", "data/coverage/evidence/field-highways.csv",
                       locator=w, access="included-record")
            if r["mc_certificate_line"]:
                c.cite(cid, "external-certificate", "McNamara propagation certificate",
                       "data/coverage/evidence/mcnamara.csv", locator=r["mc_certificate_line"],
                       audit="data/coverage/evidence/sources.json", access="included-record")
            if r["replay_ref"]:
                name, line = r["replay_ref"].split(":")
                path = ("data/shape-review/" if name.endswith(".gz") else "data/") + name
                c.cite(cid, "archived-replay", "blank propagation", path, locator=line, access="included-record")
    pilots(c)
    add_claims(c)
    add_excursions(c, WORDS)
    c.validate()
    if len(cards) != len(atlas) or len(data) != len({r["rule"] for r in data}):
        raise ValueError("Duplicate rule or card")
    cards["data/claims.csv"] = table(CLAIMS, c.claims.values())
    cards["data/evidence.csv"] = table(EVIDENCE, c.records)
    return cards


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    files = products()
    for name, text in files.items():
        target = ROOT / name
        if target.exists() and target.read_bytes() == text.encode():
            continue
        if args.check:
            raise SystemExit(f"Evidence differs at {name}")
        target.write_bytes(text.encode())
    print(f"Checked {len(files) - 2:,} rule cards and both claim tables.")


if __name__ == "__main__":
    main()
