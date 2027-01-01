"""Build the blank-start rule coverage index from the archived evidence, or verify it offline."""
import argparse
from hashlib import sha256
from atlas_navigation import mast, foot
from coverage_summary import pages
import csv
import gzip
import io
import json
import re
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data/coverage"
EVIDENCE = DATA / "evidence"
MIRROR = str.maketrans("LR", "RL")
DELAYED_REV = "a6182cffaedc56688d76156540d62d51bbbc6fb7"
LOG_REV = "a2ec3f22dec2ddf660233f50b3d5594142f13136"
LOG_FAMILY = "logarithmic radius (Lean)"
EDGE_WORD = "LRRRRRRLLLLLRRLR"
EDGE_REV = "5d1dc1056e7c6d98a103063cb20bda9dca50b14c"
EDGE_FAMILY = "four-sided expansion (compiled entrance + Lean)"
SHORT_EXCLUSIONS = {
    "LLLRR": "logarithmic growth (Miller, reflected in Lean)",
    "LRLRRR": "column sweeper (external entrance + Lean)",
    "LLLLLRLL": "expanding square (Lean)",
    "LLLLRLLL": "expanding square (Lean)",
    "LRRRLLLR": "expanding square (Lean)",
    "LLRRLRLL": "widening west strip (Lean)",
}
LABELS = {
    "atlas": "Atlas plate and proof",
    "external": "External highway certificate",
    "replay": "Atlas replay certificate",
    "repetition": "Highway by literal repetition",
    "report": "Reported highway awaiting proof",
    "excluded": "Proved non-highway",
    "finite": "Finite evidence only",
}
FIELDS = """rule length status proof_basis period dx dy volunteer_number volunteer_id mc_certificate_line
replay_ref mc_report_line historical_report_line equivalent_report exclusion roster_line field_endpoint
primary_phase2 primary_status primary_phase3 historical_depth frontier_depth mc_sweep mc_1b mc_long mc_recheck
wide_windows""".split()


def logarithmic():
    """Exact copy of studies/logarithmic/theorems.csv at LOG_REV."""
    path = DATA / "logarithmic.csv"
    assert sha256(path.read_bytes()).hexdigest() == "b026d6ed886c511c168fd76d763a783c9f573b0d8305ce47f0936e28be510eef"
    rows = {}
    for row in records(path):
        word = row["word"]
        assert word not in rows and row["growth"] == "Audit.word_" + word
        assert row["first_returns"] == "TurmiteLean.Highways.PairedCrossings.returns_" + word
        rows[word] = row
    assert len(rows) == 167
    return rows


def records(path):
    opener = gzip.open if path.suffix == ".gz" else open
    with opener(path, "rt", newline="") as stream:
        yield from csv.DictReader(stream)


LOG_WORDS = logarithmic()
FACE_REV = "35db5b8d634bb0183cd04427874605dec380cd3a"
FACE_FAMILY = "starting-room recurrence (Lean)"


def face_parity():
    """Exact copy of studies/face-parity/theorems.csv at FACE_REV."""
    path = DATA / "face-parity.csv"
    assert sha256(path.read_bytes()).hexdigest() == "926a6a1385d89ca5782937ef62bbb7eda666f8db166cd42c6f5472d3c45ab5c8"
    result = {}
    for row in records(path):
        w = row["word"]
        assert re.fullmatch("L[LR]{11,15}", w) and w not in result
        assert row["mirror"] == w.translate(MIRROR)
        assert row["theorem"] == "TurmiteLean.Highways.FaceParity.Words.check_" + w
        assert row["module"] == ("Eight" if len(w) == 16 else "Thirteen")
        assert 0 < int(row["rate"]) <= (16 if len(w) == 16 else 15)
        result[w] = row
    assert Counter(r["module"] for r in result.values()) == {"Thirteen": 13, "Eight": 8}
    return result


FACE_WORDS = face_parity()
HOMING_REV = "0cd7bc4133dc38b270885f8316db51aa4316c7a7"
HOMING_FAMILY = "homing ants (Miller, positional transfer in Lean)"


def homing():
    """Literal WordWalker theorems from studies/face-parity/atlas at HOMING_REV."""
    path = DATA / "homing.csv"
    assert sha256(path.read_bytes()).hexdigest() == "0b8b6d71afc4c563bff8a715f9007099c80ed953479f0ffbbae52b03d3a5de12"
    rows = {}
    for row in records(path):
        word = row["word"]
        assert word not in rows and re.fullmatch(r"L[LR]{4,15}", word)
        assert row["mirror"] == word.translate(MIRROR)
        assert row["theorem"] == "AtlasBridge.atlas_" + word
        rows[word] = row
    assert len(rows) == 360
    return rows


HOMING_WORDS = homing()
EQUALITY_REV = "d0911a69a5e3dad2768f0755febd9e313f041b9c"
EQUALITY_FAMILY = "homing ants at θ = 1 (square-root bound in Lean)"


def homing_equality():
    """Exact copy of studies/face-parity/equality/theorems.csv at EQUALITY_REV."""
    path = DATA / "homing-equality.csv"
    assert sha256(path.read_bytes()).hexdigest() == "9aff036d391e789a9ee9edf15eb567fd32ae44d67d58177860c1e9481abfeb33"
    rows = {}
    for row in records(path):
        word = row["word"]
        assert word not in rows and word not in HOMING_WORDS
        assert re.fullmatch(r"L[LR]{8,15}", word)
        assert row["mirror"] == word.translate(MIRROR) and row["theta"] == "1"
        assert row["theorem"] == "AtlasBridge.Boundary.atlas_" + word
        rows[word] = row
    assert len(rows) == 80
    return rows


EQUALITY_WORDS = homing_equality()


def number(word):
    bits = word.translate(MIRROR) if word.endswith("L") else word
    return int(bits[::-1].replace("R", "1").replace("L", "0"), 2)


def literal(n):
    word = format(n, "b")[::-1].replace("0", "L").replace("1", "R")
    return word if word.startswith("L") else word.translate(MIRROR)


def primitive(word):
    return word[:(word + word).index(word, 1)]


def exclusion(word):
    if "R" not in word:
        return "four-cell square"
    n = len(word)
    if n % 2 == 0 and any(all(word[i] == word[(i + 1) % n] for i in range(s, n, 2)) for s in (0, 1)):
        return "even cyclic runs"
    return ""


def vector(row, key="period"):
    return tuple(int(row[k]) for k in (key, "dx", "dy"))


def csv_text(fields, rows):
    out = io.StringIO(newline="")
    writer = csv.DictWriter(out, fields, lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return out.getvalue()


def build():
    words = [literal(n) for n in range(1, 65536)]
    assert LOG_WORDS.keys() == {w for w in words if re.fullmatch(r"(?:L{3,}RR)+L*", w)}
    assert len(set(words)) == 65535 and all(number(w) == n for n, w in enumerate(words, 1))
    atlas = {a["rule"]: a for a in records(ROOT / "data/highways.csv")}
    clocks = {a["rule"]: a for a in records(EVIDENCE / "search-clocks.csv")}
    assert set(clocks) == set(words) and set(atlas) <= set(clocks)
    assigns = {int(a["number"]): a for a in records(EVIDENCE / "assignments.csv")}
    descriptors = {int(a["id"]): a for a in records(EVIDENCE / "descriptors.csv")}
    wide = Counter(a["rule"] for a in records(EVIDENCE / "extended-period-windows.csv"))
    rosters = {}
    for line, a in enumerate(records(EVIDENCE / "non-highway-roster.csv"), 2):
        rosters.setdefault(a["rule"], (a["family"], line))
    assert set(rosters) <= set(clocks)
    history = {}
    for line, a in enumerate(records(EVIDENCE / "historical-reports.csv"), 2):
        match = re.search(r"period (\d+), drift \((-?\d+),\s*(-?\d+)\)", a["event"])
        assert match, a
        history.setdefault(a["rule"], (line, tuple(map(int, match.groups()))))

    certs, reports, mc_clocks = {}, {}, defaultdict(dict)
    for line, a in enumerate(records(EVIDENCE / "mcnamara.csv"), 2):
        word, kind = a["rule"], a["record"]
        assert word in clocks
        if kind in ("rectangle", "forward_footprint"):
            v, t = vector(a), int(a["clock"])
            if word in certs:
                assert certs[word][0] == v
            if word not in certs or t < certs[word][1]:
                certs[word] = (v, t, line)
        else:
            if a["clock"]:
                mc_clocks[word][kind] = max(int(a["clock"]), mc_clocks[word].get(kind, 0))
            if a["period"] and kind in ("board_recheck", "conf"):
                v = vector(a)
                assert any(v[1:])
                if word in reports:
                    assert reports[word][0] == v, (word, a)
                if word not in reports or kind == "board_recheck":
                    reports[word] = (v, line)
    replays = {}
    for path in sorted((ROOT / "data/shape-review").glob("*-replays.csv.gz")):
        for line, a in enumerate(records(path), 2):
            if len(a["word"]) > 16:
                continue
            word = literal(int(a["number"]))
            assert a["word"] in (word, word.translate(MIRROR))
            p, x, y = vector(a, "published_period")
            v = (p, x if word == a["word"] else -x, y)
            if word in replays:
                assert v == replays[word][0]
            else:
                replays[word] = (v, path.name + ":" + str(line))

    for sheet in ("nine", "ten"):
        for line, a in enumerate(records(ROOT / "data" / sheet / "certificates.csv"), 2):
            word = a["rule"]
            assert word not in replays and word in reports
            assert vector(a) == reports[word][0]
            replays[word] = (vector(a), f"{sheet}/certificates.csv:{line}")

    for line, a in enumerate(records(ROOT / "data/eleven/certificates.csv"), 2):
        word = a["rule"]
        assert word not in replays and literal(int(a["volunteer_number"])) == word
        assert assigns[number(word)]["november_2026"] == a["highway_id"]
        replays[word] = (vector(a), f"eleven/certificates.csv:{line}")

    for sheet in ("thirteen", "fourteen", "fifteen", "sixteen"):
        for line, a in enumerate(records(ROOT / "data" / sheet / "certificates.csv"), 2):
            word = a["rule"]
            assert word not in replays and literal(int(a["number"])) == word
            assert assigns[number(word)]["november_2026"] == a["highway_id"]
            replays[word] = (vector(a), f"{sheet}/certificates.csv:{line}")

    for line, a in enumerate(records(ROOT / "data/sweep/certificates.csv"), 2):
        word = a["rule"]
        assert word not in replays and word in clocks
        replays[word] = (vector(a), f"sweep/certificates.csv:{line}")
    # The longer prefix panel is disjoint from the eight earlier sweep plays.
    advance = ROOT / "data/sweep/advance"
    for filename, digest in {'blank.csv': 'eecb344c1af1d311c2f0c3e3a16ba4aa3df59de94d6c7a50b6d9e956d8018646', 'validated.csv': '46593998945871b7432432331d78f16690ebec815981ca4d9cfee7fcba5021f8', 'LLRLRRLLLLLLLLLR.proof': '9f5a356f13623f738026453a50060fb2855caffed6f27ad5bdfe426ec8847f39'}.items():
        assert sha256((advance / filename).read_bytes()).hexdigest() == digest
    plans = {r["rule"]: r for r in records(advance / "validated.csv")}
    assert len(plans) == 31
    fresh = list(records(advance / "blank.csv"))
    assert len(fresh) == len({r["rule"] for r in fresh}) == 32
    for line, a in enumerate(fresh, 2):
        word = a["rule"]
        assert len(word) <= 16 and word.startswith("LLRLRRLLL") and word not in replays
        if word in plans:
            assert a["outcome"] == "Expansion" and a["limit"] == plans[word]["limit"]
            assert a["prefix"] == plans[word]["first_t"]
        else:
            assert word == "LLRLRRLLLLLLLLLR" and a["outcome"] == "Highway"
            certificate = (advance / (word+".proof")).read_text().splitlines()
            assert certificate[0].split()[:5] == [word, a["protocol_stop"], a["period"], a["dx"], a["dy"]]
            assert certificate[1].split()[:3] == [a["path_onset"], a["pose_onset"], a["read_onset"]]
            replays[word] = (vector(a), f"sweep/advance/blank.csv:{line}")
    squares = {"LLLRLLLLLLLLLR", "LLLRLLLLLLLLLLR", "LRRRLRRRRRRRRRR", "LRRRLR", "LRRRRLLR", "LRLLLLLLLLRL", "LRLLLLLLLLLLLLRL"}
    field = {r["rule"]: vector(r, "period") for r in records(EVIDENCE / "field-highways.csv")}
    positive, negative, by_root, report_root = {}, {}, defaultdict(list), defaultdict(list)
    for word in words:
        proofs = []
        if word in atlas:
            proofs.append(("atlas", vector(atlas[word], "least_period")))
            assert int(atlas[word]["volunteer_number"]) == number(word)
        if word in certs:
            proofs.append(("external", certs[word][0]))
        if word in field:
            proofs.append(("external", field[word]))
        if word in replays:
            proofs.append(("replay", replays[word][0]))
        if proofs:
            assert len({v for kind, v in proofs}) == 1, (word, proofs)
            positive[word] = proofs[0]
        family = exclusion(word) or rosters.get(word, ("",))[0]
        if word in plans:
            assert not family and word not in positive
            family = "expanding triangle (Lean)" if word == "LLRLRRLLL" else "expanding path (integer schedule)"
        if word in squares:
            assert not family
            family = "expanding square (strip induction)"
        if word == EDGE_WORD:
            assert not family and not proofs
            family = EDGE_FAMILY
        if word in SHORT_EXCLUSIONS:
            assert not family and not proofs
            family = SHORT_EXCLUSIONS[word]
        if word in LOG_WORDS:
            assert not proofs and word not in rosters
            # Keep the earlier even-run proof and the reflected LLLRR proof,
            # including its two transfers by literal repetition.
            if not family and primitive(word) != "LLLRR":
                family = LOG_FAMILY
        if word in FACE_WORDS:
            assert not proofs and not family and primitive(word) == word
            family = FACE_FAMILY
        if word in HOMING_WORDS:
            assert not proofs
            # Retain all prior families, including the inherited LLLRR powers.
            if not family and primitive(word) == word:
                family = HOMING_FAMILY
        if word in EQUALITY_WORDS:
            assert not proofs
            # Ten entries already have an even cyclic runs proof.
            if not family:
                assert primitive(word) == word
                family = EQUALITY_FAMILY
            else:
                assert family == "even cyclic runs"
        if family:
            negative[word] = family
        root = primitive(word)
        if proofs or family:
            by_root[root].append(word)
        if int(assigns[number(word)]["november_2026"]) > 1 or word in reports or word in history:
            report_root[root].append(word)

    rows = []
    for n, word in enumerate(words, 1):
        root = primitive(word)
        bases = sorted(by_root[root], key=lambda w: (len(w), w))
        if bases:
            assert all(w in positive for w in bases) or all(w in negative for w in bases), (word, bases)
            if bases[0] in positive:
                assert len({positive[w][1] for w in bases}) == 1
        a, c = assigns[n], clocks[word]
        # The three dated releases agree across this exact prefix, including 0 and 1.
        assert a["june_2023"] == a["september_2026"] == a["november_2026"]
        identifier = int(a["november_2026"])
        basis, family, observed, equivalent = "", "", None, ""
        refs = report_root[root]
        if word in positive:
            status, observed = positive[word]
            basis = word
        elif bases and bases[0] in positive:
            basis = bases[0]
            status, observed = "repetition", positive[basis][1]
        elif bases:
            status = "excluded"
            basis = word if word in negative else bases[0]
            family = negative[basis]
        elif refs:
            status = "report"
            ref = word if word in refs else min(refs, key=lambda w: (len(w), w))
            equivalent = ref if ref != word else ""
            if ref in reports:
                observed = reports[ref][0]
            elif ref in history:
                observed = history[ref][1]
            else:
                observed = (int(descriptors[int(assigns[number(ref)]["november_2026"])]["period"]), "", "")
        else:
            status = "finite"
        if identifier > 1 and observed:
            desc = descriptors[identifier]
            assert int(desc["period"]) == observed[0], (word, desc, observed)
            if observed[1] != "":
                assert sorted(map(abs, observed[1:])) == sorted(abs(int(desc[k])) for k in ("major", "minor")), word
        if observed and word in reports and status != "report":
            assert observed == reports[word][0], word
        if status == "excluded":
            assert word not in reports and identifier < 2, word
        row = dict(rule=word, length=len(word), status=status, proof_basis=basis, exclusion=family, equivalent_report=equivalent,
                   volunteer_number=n, volunteer_id=identifier, mc_certificate_line=certs.get(word, ("", "", ""))[2],
                   replay_ref=replays.get(word, ("", ""))[1], mc_report_line=reports.get(word, ("", ""))[1],
                   historical_report_line=history.get(word, ("",))[0], roster_line=rosters.get(basis, ("", ""))[1],
                   field_endpoint=c["field_endpoint"], primary_phase2=c["phase2_depth"], primary_status=c["phase2_status"],
                   primary_phase3=c["phase3_depth"], historical_depth=c["historical_depth"], frontier_depth=c["frontier_depth"],
                   wide_windows=wide[word])
        row["period"], row["dx"], row["dy"] = observed or ("", "", "")
        for field, kind in (("mc_sweep", "sweep"), ("mc_1b", "run1e9"), ("mc_long", "long_sweep"), ("mc_recheck", "board_recheck")):
            row[field] = mc_clocks[word].get(kind, "")
        rows.append(row)
    return rows


def products(rows):
    manifest = json.loads((EVIDENCE / "sources.json").read_text())
    mc_used = {r[k] for r in rows for k in ("mc_certificate_line", "mc_report_line") if r[k]}
    sources = {}
    mc = {}
    for line, a in enumerate(records(EVIDENCE / "mcnamara.csv"), 2):
        if line in mc_used:
            path = a["source"]
            sources[path] = manifest[path]["url"]
            mc[line] = [path, int(a["source_line"]), a["record"], a["clock"]]
    windows = defaultdict(list)
    for a in records(EVIDENCE / "extended-period-windows.csv"):
        windows[a["rule"]].append([a["phase"], int(a["reliable_from"]), int(a["end"]), int(a["max_period"])])
    history = {i: a["event"] for i, a in enumerate(records(EVIDENCE / "historical-reports.csv"), 2)}
    field = {r["rule"]: [line, int(r["path"]), int(r["pose"]), int(r["full"])]
             for line, r in enumerate(records(EVIDENCE / "field-highways.csv"), 2)}
    detail_data = {"field": field, "source": sources, "mc": mc, "windows": windows, "history": history}
    # Preserve the older detector clocks and their original meanings.
    detail_data["gpu"] = {a["rule"]:[int(a["steps"]), "pilot"] for a in records(ROOT/"data/frontier/pilot.csv")}
    detail_data["gpu"].update({a["rule"]:[int(a["physical_steps"]), "endpoints"]
                               for a in records(ROOT/"data/frontier/endpoints.csv")})
    detail_data["tenBillion"] = {
        a["rule"]: [int(a["physical_steps"]), a["endpoint_source"]]
        for a in records(ROOT / "data/frontier/ten-billion.csv")
    }
    detail_data["hundredBillion"] = {
        a["rule"]: [int(a["steps"]), a["source"]]
        for a in records(ROOT / "data/frontier/hundred-billion.csv")
    }
    detail_data["frontier"] = {a["rule"]:[int(a[k]) for k in ("path_onset","pose_onset","full_onset")]
                               for a in records(ROOT/"data/frontier/records.csv")}
    detail_data["sweep"] = {a["rule"]: [int(a["moves"]), a["study"], a["outcome"]]
                            for a in records(ROOT / "data/sweep/observations.csv")}
    assert len(detail_data["sweep"]) == 271
    latest = defaultdict(list)
    tallies = Counter()
    for a in records(ROOT / "data/sweep/follow-up.csv"):
        latest[a["rule"]].append([int(a["moves"]), a["study"], a["outcome"], a["source"]])
        tallies[a["study"]] += 1
    assert len(latest) == 155 and tallies == dict(depth=44, census=115, delay=2, squares=22)
    detail_data["followup"] = latest
    replication = list(records(ROOT / "data/sweep/replication.csv"))
    detail_data["replication"] = {r["rule"]: [int(r["moves"]), r["study"], r["outcome"], r["source"]] for r in replication}
    assert len(detail_data["replication"]) == len(replication) == 98
    counts = []
    files = {}
    files["data/coverage/references.js"] = "const coverageRefs = " + json.dumps(detail_data, separators=(",", ":")) + ";\n"
    for n in range(1, 17):
        group = [r for r in rows if r["length"] == n]
        assert len(group) == 2 ** (n - 1)
        c = Counter(r["status"] for r in group)
        counts.append(dict(length=n, rules=len(group), **{k: c[k] for k in LABELS}))
        values = [[r[k] if not (isinstance(r[k], str) and r[k].isdigit()) else int(r[k]) for k in FIELDS] for r in group]
        files[f"data/coverage/browser/{n:02}.js"] = "coverageChunk(" + str(n) + "," + json.dumps(values, separators=(",", ":")) + ");\n"
    total = {key: sum(r[key] for r in counts) for key in counts[0] if key != "length"}
    counts.append(dict(length="All", **total))
    files["data/coverage/rules.csv"] = csv_text(FIELDS, rows)
    files["data/coverage/by-length.csv"] = csv_text(counts[0].keys(), counts)
    files["data/coverage/fields.js"] = "const coverageFields = " + json.dumps(FIELDS) + ";\nconst coverageLabels = " + json.dumps(LABELS) + ";\n"
    files["data/coverage/fields.js"] += (
        "const logarithmicWords = new Set(" + json.dumps(list(LOG_WORDS)) + ");\n"
        "const equalityRevision = " + json.dumps(EQUALITY_REV) + ";\n"
        "const equalityWords = " + json.dumps([r["rule"] for r in rows
                                              if r["exclusion"] == EQUALITY_FAMILY]) + ";\n"
        "const homingRevision = " + json.dumps(HOMING_REV) + ";\n"
        "const homingRates = " + json.dumps({r["rule"]: HOMING_WORDS[r["rule"]]["theta"]
                                             for r in rows if r["exclusion"] == HOMING_FAMILY}) + ";\n"
        "const faceRevision = " + json.dumps(FACE_REV) + ";\n"
        "const faceRates = " + json.dumps({w: int(r["rate"]) for w, r in FACE_WORDS.items()}) + ";\n"
        "const edgeRevision = " + json.dumps(EDGE_REV) + ";\n"
        "const delayedRevision = " + json.dumps(DELAYED_REV) + ";\n"
        "const logarithmicRevision = " + json.dumps(LOG_REV) + ";\n")
    def render_row(r):
        return "<tr><th scope=\"row\">" + str(r["length"]) + "</th>" + "".join(f"<td>{v:,}</td>" for k, v in r.items() if k != "length") + "</tr>"
    template = (ROOT / "tools/coverage-template.html").read_text()
    template = template.replace("<!-- MAST -->", mast("Coverage")).replace("<!-- FOOT -->", foot())
    template = template.replace("<!-- LENGTH_ROWS -->", "\n".join(map(render_row, counts[:-1]))).replace(
        "<!-- TOTAL_ROW -->", render_row(counts[-1]))
    files.update(pages(rows, counts, template))
    return files


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    coverage = build()
    for name, content in products(coverage).items():
        path = ROOT / name
        if args.check:
            if path.read_bytes() != content.encode():
                raise SystemExit("Coverage index differs at " + name)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(len(coverage), dict(Counter(r["status"] for r in coverage)))
