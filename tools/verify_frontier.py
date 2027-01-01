"""Check batch membership, evidence bindings and kernel receipts without rerunning simulations."""

from collections import Counter
from hashlib import sha256
import json
from build_coverage import EQUALITY_FAMILY, EQUALITY_WORDS
from build_coverage import HOMING_FAMILY, HOMING_WORDS
from build_coverage import FACE_WORDS, FACE_FAMILY, LOG_WORDS, LOG_FAMILY, EDGE_WORD, EDGE_FAMILY
from build_frontier import ROOT, DATA, BATCH, STATUS, METHOD, KEYS, read
from build_shape_index import draw_id, digest
from shape_geometry import edge_pattern, shape_word
from frontier_yield import signals

LEAN = BATCH / "lean"
NS = "TurmiteLean.Highways.Frontier."


def indexed(rows):
    by_word = {r["rule"]: r for r in rows}
    assert len(by_word) == len(rows)
    return by_word


def check_kernel(words, receipts=LEAN, module="AllCases"):
    required = {"Propagation", module} | {"Cases." + w for w in words}
    # The 406-case campaign and the original 838-case library each used AllCases.
    imports = receipts if module == "AllCases" else LEAN
    checked = set()
    for receipt in (receipts / "kernel").glob("*.json"):
        log = json.loads(receipt.read_text())
        assert log["command"] == ["leanchecker", *log["source_sha256"]]
        assert log["returncode"] == 0 and not log["stderr"] and not log["stdout"]
        for name, expected in log["source_sha256"].items():
            assert name in required and name not in checked
            base = imports if name == module else LEAN
            assert sha256((base / (name.replace(".", "/") + ".lean")).read_bytes()).hexdigest() == expected
            checked.add(name)
    assert checked == required
    assert (imports / (module + ".lean")).read_text().splitlines() == ["import Cases." + w for w in sorted(words)]
    axioms = {NS + w + "." + theorem for w in words for theorem in ("prepared", "blank_if_entry")}
    if module == "AllCases":
        axioms.add(NS + "Zone.certify")
    assert (receipts / "axioms.txt").read_text().splitlines() == [
        name + "  propext, Classical.choice, Quot.sound" for name in sorted(axioms)
    ]


def verify_hundred(recent, survivors, cases, checks):
    folder = BATCH / "hundred-billion"
    path = BATCH / "hundred-billion.csv"
    hundred = indexed(read(path))
    screen = indexed(read(folder / "screen.csv"))
    signed = json.loads((folder / "signed.json").read_text())
    signoff = json.loads((folder / "signoff.json").read_text())
    manifest = indexed(json.loads((folder / "certificates.json").read_text()))
    assert len(hundred) == signed["inputs"] == 20493 and hundred.keys() == screen.keys() == survivors
    assert len(recent) == signed["conditional_highways"] == signoff["certificates"] == 406
    assert signed["horizon"] == 10**11 and signed["finite"] == len(survivors - recent)
    assert signed["endpoints"] == sha256(path.read_bytes()).hexdigest()
    assert signed["proof"] == sha256((folder / "signoff.json").read_bytes()).hexdigest()
    assert signoff["status"] == "passed" and signoff["review_needed"] == []
    assert signoff["manifest_sha256"] == sha256((folder / "certificates.json").read_bytes()).hexdigest()
    assert signoff["imports_sha256"] == sha256((folder / "AllCases.lean").read_bytes()).hexdigest()
    assert (folder / signoff["combined_receipt"]).read_bytes() == (folder / "kernel/AllCases.json").read_bytes()
    assert recent == manifest.keys() == {w for w, r in hundred.items() if r["outcome"] == "conditional highway"}
    for w, r in hundred.items():
        s = screen[w]
        n, stop = int(r["steps"]), int(s["gpu_steps"])
        assert 0 < stop <= n <= 10**11 and int(r["d"]) in range(4)
        assert 0 <= int(s["nonzero_10B"]) <= 10**10 and s["edge"] in ("0", "1")
        if r["source"] == "sparse":
            assert s["edge"] == "1" and stop < n and r["edge"] == "0"
        else:
            assert r["source"] == s["batch"] and stop == n and r["edge"] == s["edge"]
        if w in recent:
            row, cert = cases[w], manifest[w]
            assert row["stage"] == r["source"] and s["edge"] == "1"
            assert 10**10 < int(row["path_onset"]) <= int(checks[w]["steps"]) <= n
            assert all(int(row[k]) == cert[k] for k in KEYS)
            assert row["trace_sha256"] == cert["trace_sha256"]
            assert cert["case_sha256"] == sha256((LEAN / "Cases" / (w + ".lean")).read_bytes()).hexdigest()
            assert all(r[k] == checks[w][k] for k in ("period", "dx", "dy"))
        else:
            assert n == 10**11 and r["edge"] == "0" and r["outcome"] == "finite only"
    assert Counter((r["source"] == "sparse", w in recent) for w, r in hundred.items()) == {
        (False, True): 291, (True, True): 115, (False, False): 18877, (True, False): 1210
    }
    signals(hundred, screen, recent)
    check_kernel(recent, folder)
    assert (LEAN / "HundredBillion.lean").read_bytes() == (folder / "AllCases.lean").read_bytes()
    assert (LEAN / "AllFrontier.lean").read_text().splitlines() == ["import AllCases", "import HundredBillion"]
    for name in ("HundredBillion", "AllFrontier"):
        log = json.loads((folder / (name + ".json")).read_text())
        assert log["command"] == ["leanchecker", name]
        assert log["source_sha256"] == {name: sha256((LEAN / (name + ".lean")).read_bytes()).hexdigest()}
        assert log["returncode"] == 0 and not log["stderr"] and not log["stdout"]
    return hundred


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cases, entries, checks, pilot, endpoints = [
        indexed(read(BATCH / name))
        for name in ("records.csv", "entries.csv", "replays.csv", "pilot.csv", "endpoints.csv")
    ]
    forward = indexed(json.loads((BATCH / "independent.json").read_text()))
    words = set(cases)
    assert len(words) == 1244 and words == entries.keys() == checks.keys() == forward.keys()
    assert Counter(x["cohort"] for x in cases.values()) == {
        "Hundred billion": 406,
        "Ten billion": 384,
        "Pilot": 63,
        "Untouched": 338,
        "Radeon survivor": 53,
    }
    assert len(pilot) == 8192 and len(endpoints) == 21268 and len(set(pilot) & set(endpoints)) == 3926
    assert {w for w, r in pilot.items() if r["outcome"] == "passes_replay"} == {
        w for w in words if cases[w]["cohort"] == "Pilot"
    }
    late = {w for w in words if cases[w]["cohort"] == "Ten billion"}
    recent = {w for w in words if cases[w]["cohort"] == "Hundred billion"}
    deep = indexed(read(BATCH / "ten-billion.csv"))
    assert {w for w, r in endpoints.items() if r["outcome"] == "highway"} == (words - late - recent) & endpoints.keys()
    assert deep.keys() == {w for w, r in endpoints.items() if r["outcome"] == "finite_only"}
    assert {w for w, r in deep.items() if r["outcome"] == "highway"} == late
    assert Counter(r["batch"][0] for r in deep.values()) == {"m": 17997, "r": 2880}
    assert Counter((deep[w]["batch"][0], deep[w]["endpoint_source"]) for w in late) == {
        ("m", "gpu"): 365, ("m", "wide"): 5, ("r", "gpu"): 14
    }
    assert Counter(r["endpoint_source"] for w, r in deep.items() if w not in late) == {
        "gpu": 18340, "wide": 1724, "sparse": 429
    }
    for w, d in deep.items():
        stop, n = int(d["gpu_stop"]), int(d["physical_steps"])
        assert 0 < stop <= n <= 10**10 and (d["endpoint_source"] == "gpu") == (stop == n)
        assert int(d["heading"]) in range(4)
        if w in late:
            assert cases[w]["stage"] == d["batch"] and d["physical_steps"] == checks[w]["steps"]
            assert 10**9 < int(cases[w]["full_onset"]) <= n < 10**10
        else:
            assert n == 10**10 and d["outcome"] == "finite_only"
    assert all(r["physical_steps"] == "1000000000" for r in endpoints.values())
    ledger = indexed(read(DATA / "coverage/rules.csv"))
    assert sum(r["outcome"] == "finite_only" for r in endpoints.values()) == 20877
    # The endpoint table is historical. Compare later proofs by exact spelling.
    survivors = endpoints.keys() - (words - recent)
    hundred = verify_hundred(recent, survivors, cases, checks)
    settled = survivors & LOG_WORDS.keys()
    assert len(settled) == 17 and EDGE_WORD in survivors - settled
    assert ledger[EDGE_WORD]["exclusion"] == EDGE_FAMILY and ledger[EDGE_WORD]["status"] == "excluded"
    assert all(ledger[w]["status"] == "excluded" and ledger[w]["exclusion"] == LOG_FAMILY for w in settled)
    recurring = {w for w in FACE_WORDS if len(w) == 16}
    assert len(recurring) == 8 and recurring <= survivors - settled - {EDGE_WORD}
    assert all(ledger[w]["status"] == "excluded" and ledger[w]["exclusion"] == FACE_FAMILY
               and ledger[w]["proof_basis"] == w for w in recurring)
    remaining = survivors - settled - {EDGE_WORD} - recurring
    homing = remaining & HOMING_WORDS.keys()
    assert len(homing) == 47
    assert all(ledger[w]["status"] == "excluded" and ledger[w]["exclusion"] == HOMING_FAMILY
               and ledger[w]["proof_basis"] == w for w in homing)
    remaining -= homing
    equality = remaining & EQUALITY_WORDS.keys()
    assert len(equality) == 18
    assert all(ledger[w]["status"] == "excluded" and ledger[w]["exclusion"] == EQUALITY_FAMILY
               and ledger[w]["proof_basis"] == w for w in equality)
    remaining -= equality
    assert len(remaining) == 20402 and recent <= remaining
    remaining -= recent
    assert len(remaining) == 19996 and all(ledger[w]["status"] == "finite" for w in remaining)
    atlas = indexed(read(DATA / "highways.csv"))
    members = indexed(read(DATA / "shape-members.csv"))
    proofs = indexed(
        [r for r in json.loads((DATA / "proof-records.json").read_text()) if r["kind"] == METHOD]
    )
    folder = DATA / "late-twelve"
    red = DATA / "radeon-twelve"
    seven = indexed(read(folder / "records.csv"))
    radeon = indexed(read(red / "records.csv"))
    ten_folder = DATA / "radeon-ten"
    ten_rules = indexed(read(ten_folder / "records.csv"))
    twelve = {**seven, **radeon, **ten_rules}
    assert len(twelve) == 48 and len(radeon) == 20 and len(ten_rules) == 21
    assert words == proofs.keys()
    assert words | radeon.keys() | ten_rules.keys() == {w for w in atlas if atlas[w]["prior_status"] == STATUS}
    gpu = indexed(read(folder / "metal.csv") + read(red / "endpoints.csv") + read(ten_folder / "endpoints.csv"))
    assert gpu.keys() == twelve.keys()
    assert sum(gpu[w]["first_drift"] == "0" for w in seven) == 6
    assert sum(gpu[w]["first_drift"] == "0" for w in radeon) == 17
    assert sum(gpu[w]["first_drift"] == "0" for w in ten_rules) == 13
    assert Counter(gpu[w]["side"] for w in ten_rules) == {"4096": 19, "8192": 2}
    check_kernel(ten_rules, ten_folder, "RadeonTen")
    check_kernel(seven, folder, "LateTwelve")
    check_kernel(radeon, red, "RadeonTwelve")
    for key, added, more in [("shape_id", 2, 3), ("traversal_id", 5, 15)]:
        earlier = {r[key] for w, r in members.items() if w not in recent and w not in twelve}
        assert len({r[key] for r in seven.values()} - earlier) == added
        previous = Counter(r[key] for w, r in members.items() if w not in recent and w not in radeon and w not in ten_rules)
        assert len({r[key] for r in radeon.values()} - previous.keys()) == more
        field = "earlier_drawings" if key == "shape_id" else "earlier_orders"
        assert all(previous[r[key]] == int(r[field]) for r in radeon.values())
        previous = Counter(r[key] for w, r in members.items() if w not in recent and w not in ten_rules)
        distinct = {r[key] for r in ten_rules.values()}
        assert len(distinct) == (20 if key == "shape_id" else 21)
        assert len(distinct - previous.keys()) == (5 if key == "shape_id" else 14)
        assert all(previous[r[key]] == int(r[field]) for r in ten_rules.values())
    for k, count, new, latest, added in [
        ("shape_id", 399, 257, 235, 124), ("traversal_id", 752, 716, 357, 329)
    ]:
        current = {r[k] for w, r in cases.items() if w not in recent}
        old = {r[k] for w, r in members.items() if w not in words and w not in twelve}
        assert len(current) == count and len(current - old) == new
        ten = {cases[w][k] for w in late}
        previous = {r[k] for w, r in members.items() if w not in recent and w not in late and w not in twelve}
        assert len(ten) == latest and len(ten - previous) == added
        before = {r[k] for w, r in members.items() if w not in recent}
        extra = {cases[w][k] for w in recent}
        assert (len(extra), len(extra - before), len(current | extra)) == (
            (213, 118, 539) if k == "shape_id" else (379, 349, 1112)
        )
    check_kernel(words - recent)
    methods = {}
    archive = json.loads((DATA / "proof-records.json").read_text())
    for batch, path, method in [
        (seven, folder, "Late twelve · blank replay and conditional Lean propagation"),
        (ten_rules, ten_folder, "Radeon ten · blank replay and conditional Lean propagation"),
        (radeon, red, "Radeon twelve · blank replay and conditional Lean propagation"),
    ]:
        for dest, src in [
            (entries, read(path / "entries.csv")),
            (checks, read(path / "replays.csv")),
            (forward, json.loads((path / "independent.json").read_text())),
            (proofs, [r for r in archive if r["kind"] == method]),
        ]:
            extra = indexed(src)
            assert extra.keys() == batch.keys()
            dest.update(extra)
        for w, r in batch.items():
            methods[w] = method
            assert len(w) == 12
            if w in seven:
                assert r["external_word"] == w.translate(str.maketrans("LR", "RL"))
                assert atlas[w]["prior_status"] == "Previously reported"
                assert atlas[w]["source"].endswith("/data/B.jsonl#L" + r["external_line"])
                assert 10**8 < int(r["path_onset"]) <= int(gpu[w]["steps"]) < 2 * 10**8
            elif w in ten_rules:
                assert atlas[w]["source"].endswith("/data/radeon-ten/README.md")
                assert 10**9 < int(r["path_onset"]) <= int(gpu[w]["steps"]) < 10**10
            else:
                assert atlas[w]["source"].endswith("/data/radeon-twelve/README.md")
                assert 2 * 10**8 < int(r["path_onset"]) <= int(gpu[w]["steps"]) < 10**9
            assert gpu[w]["edge"] == "1" and gpu[w]["steps"] == checks[w]["steps"]
            assert all(gpu[w][k] == checks[w][k] == str(proofs[w][k]) for k in ("period", "dx", "dy"))
            cases[w] = dict(r, replay_start=checks[w]["replay_start"])
    for w, r in cases.items():
        assert ledger[w]["status"] == "atlas" and len(w) == (12 if w in twelve else 16) and w[0] == "L"
        assert all(atlas[w][k] == members[w][k] == r[k] for k in KEYS)
        assert atlas[w]["proof"] == methods.get(w, METHOD) and r["volunteer_id"] == ledger[w]["volunteer_id"] == "0"
        a, b, c, p, x, y = (int(r[k]) for k in KEYS)
        assert 0 <= a <= b <= c <= int(r["replay_start"])
        trace_file = DATA / "traces" / (w + ".csv")
        trace = read(trace_file)
        turns = "".join(w[int(t["read"])] for t in trace)
        assert len(trace) == p and [int(t["phase"]) for t in trace] == list(range(p))
        assert draw_id(edge_pattern(turns)) == members[w]["shape_id"] == r["shape_id"]
        assert digest(shape_word(turns)) == members[w]["traversal_id"] == r["traversal_id"]
        page = (ROOT / "shapes" / (r["shape_id"][:20] + ".html")).read_text()
        assert 'id="t-' + r["traversal_id"][:20] + '"' in page and "index.html#" + w in page
        f, e, j, proof = forward[w], entries[w], checks[w], proofs[w]
        assert (
            sha256(trace_file.read_bytes()).hexdigest()
            == r["trace_sha256"]
            == f["trace_sha256"]
            == j["trace_sha256"]
            == proof["trace_sha256"]
        )
        assert f["onsets"] == [a, b, c] and (f["least_period"], f["dx"], f["dy"]) == (p, x, y)
        assert j["returncode"] == "0" and j["message"] == f"onsets {a} {b} {c}"
        assert int(j["steps"]) - p == int(j["replay_start"]) == int(r["replay_start"])
        assert e["entry_test"] == "pass" and e["entry_sha256"] == f["tape_sha256"] and int(e["move"]) == c
        assert proof["declaration"] == NS + w + ".blank_if_entry" and proof["certified_from"] == c
        src = LEAN / "Cases" / (w + ".lean")
        assert (
            ROOT / proof["source"] == src and sha256(src.read_bytes()).hexdigest() == proof["source_sha256"]
        )
        text = src.read_text()
        assert f"def clock : Nat := {c}\n" in text and f"def period : Nat := {p}\n" in text
        assert f"namespace {NS}{w}\n" in text and "theorem blank_if_entry (hit : band.Entry" in text
        if w in endpoints or w in gpu:
            if w in gpu or w in recent:
                measured = hundred[w] if w in recent else gpu[w]
                q = dict(measured, heading=measured["d"], physical_steps=measured["steps"])
                assert (p, x, y) == tuple(int(q[k]) for k in ("period", "dx", "dy"))
            else:
                q = deep[w] if w in late else endpoints[w]
            if w not in late and w not in gpu and w not in recent:
                assert all(q[k] == r[k] for k in KEYS) and q["predicted_pose_check"] == "pass"
            n, i = divmod(int(q["physical_steps"]) - c, p)
            assert (int(q["x"]), int(q["y"]), int(q["heading"])) == (
                int(trace[i]["x"]) + n * x,
                int(trace[i]["y"]) + n * y,
                int(trace[i]["incoming_heading"]),
            )
    print(
        "1,244 frontier records and 48 twelve-letter rules with conditional Lean certificates, 1,208 endpoint predictions and 20,493 historical survivors checked (406 highways, 91 exclusions, 19,996 open)."
    )


if __name__ == "__main__":
    main()
