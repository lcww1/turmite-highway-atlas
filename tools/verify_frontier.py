"""Check batch membership, evidence bindings and kernel receipts without rerunning simulations."""

from collections import Counter
from hashlib import sha256
import json
from build_coverage import LOG_WORDS, LOG_FAMILY, EDGE_WORD, EDGE_FAMILY
from build_frontier import ROOT, DATA, BATCH, STATUS, METHOD, KEYS, read
from build_shape_index import draw_id, digest
from shape_geometry import edge_pattern, shape_word

LEAN = BATCH / "lean"
NS = "TurmiteLean.Highways.Frontier."


def indexed(rows):
    by_word = {r["rule"]: r for r in rows}
    assert len(by_word) == len(rows)
    return by_word


def check_kernel(words):
    required = {"Propagation", "AllCases"} | {"Cases." + w for w in words}
    checked = set()
    for receipt in (LEAN / "kernel").glob("*.json"):
        log = json.loads(receipt.read_text())
        assert log["command"] == ["leanchecker", *log["source_sha256"]]
        assert log["returncode"] == 0 and not log["stderr"] and not log["stdout"]
        for name, expected in log["source_sha256"].items():
            assert name in required and name not in checked
            assert sha256((LEAN / (name.replace(".", "/") + ".lean")).read_bytes()).hexdigest() == expected
            checked.add(name)
    assert checked == required
    assert (LEAN / "AllCases.lean").read_text().splitlines() == ["import Cases." + w for w in sorted(words)]
    axioms = {NS + w + "." + theorem for w in words for theorem in ("prepared", "blank_if_entry")}
    axioms.add(NS + "Zone.certify")
    assert (LEAN / "axioms.txt").read_text().splitlines() == [
        name + "  propext, Classical.choice, Quot.sound" for name in sorted(axioms)
    ]


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cases, entries, checks, pilot, endpoints = [
        indexed(read(BATCH / name))
        for name in ("records.csv", "entries.csv", "replays.csv", "pilot.csv", "endpoints.csv")
    ]
    forward = indexed(json.loads((BATCH / "independent.json").read_text()))
    words = set(cases)
    assert len(words) == 838 and words == entries.keys() == checks.keys() == forward.keys()
    assert Counter(x["cohort"] for x in cases.values()) == {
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
    deep = indexed(read(BATCH / "ten-billion.csv"))
    assert {w for w, r in endpoints.items() if r["outcome"] == "highway"} == (words - late) & endpoints.keys()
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
    survivors = endpoints.keys() - words
    settled = survivors & LOG_WORDS.keys()
    assert len(settled) == 17 and EDGE_WORD in survivors - settled
    assert ledger[EDGE_WORD]["exclusion"] == EDGE_FAMILY and ledger[EDGE_WORD]["status"] == "excluded"
    assert all(ledger[w]["status"] == "excluded" and ledger[w]["exclusion"] == LOG_FAMILY for w in settled)
    remaining = survivors - settled - {EDGE_WORD}
    assert len(remaining) == 20475 and all(ledger[w]["status"] == "finite" for w in remaining)
    atlas = indexed(read(DATA / "highways.csv"))
    members = indexed(read(DATA / "shape-members.csv"))
    proofs = indexed(
        [r for r in json.loads((DATA / "proof-records.json").read_text()) if r["kind"] == METHOD]
    )
    assert words == proofs.keys() == {w for w in atlas if atlas[w]["prior_status"] == STATUS}
    for k, count, new, latest, added in [
        ("shape_id", 399, 257, 235, 124), ("traversal_id", 752, 716, 357, 329)
    ]:
        current = {r[k] for r in cases.values()}
        old = {r[k] for w, r in members.items() if w not in words}
        assert len(current) == count and len(current - old) == new
        ten = {cases[w][k] for w in late}
        previous = {r[k] for w, r in members.items() if w not in late}
        assert len(ten) == latest and len(ten - previous) == added
    check_kernel(words)
    for w, r in cases.items():
        assert ledger[w]["status"] == "atlas" and len(w) == 16 and w[0] == "L"
        assert all(atlas[w][k] == members[w][k] == r[k] for k in KEYS)
        assert atlas[w]["proof"] == METHOD and r["volunteer_id"] == ledger[w]["volunteer_id"] == "0"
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
        if w in endpoints:
            q = deep[w] if w in late else endpoints[w]
            if w not in late:
                assert all(q[k] == r[k] for k in KEYS) and q["predicted_pose_check"] == "pass"
            n, i = divmod(int(q["physical_steps"]) - c, p)
            assert (int(q["x"]), int(q["y"]), int(q["heading"])) == (
                int(trace[i]["x"]) + n * x,
                int(trace[i]["y"]) + n * y,
                int(trace[i]["incoming_heading"]),
            )
    print(
        "838 records and conditional Lean certificates, 775 endpoint predictions and 20,493 historical survivors checked (18 later exclusions)."
    )


if __name__ == "__main__":
    main()
