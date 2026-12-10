"""Check the period-332 addition, its three possible literal words and its source comparisons."""
import argparse
import csv
import gzip
import hashlib
import itertools
import json
import subprocess
from pathlib import Path

from build_shape_index import digest, draw_id
from shape_geometry import DELTAS, MIRROR, edge_pattern, shape_word
from verify_shapes import common_strip_match, read_rows
from verify_short_rules import verify_endpoint

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
FOLDER = DATA / "period-332"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def required_opening(points, turns, dx, dy):
    # Work at sites visited in the central copy. A translate farther than this
    # many periods cannot meet a central site even on the narrower axis.
    bounds = [(max(axis) - min(axis)) // abs(d) for axis, d in zip(zip(*points), (dx, dy)) if d]
    span = min(bounds)
    words = {site: [] for site in points}
    for k in range(-span, span + 1):
        for phase, ((x, y), turn) in enumerate(zip(points, turns)):
            site = x + k*dx, y + k*dy
            if site in words:
                words[site].append([k,phase,turn])
    depth = max(map(len, words.values()))
    witness = min(site for site, visits in words.items() if len(visits) == depth)
    def letters(visits):
        return "".join(turn for _,_,turn in visits)
    longest = letters(words[witness])
    assert all(longest.startswith(letters(visits)) for visits in words.values())
    return longest, {"site":list(witness), "copy_phase_turn":words[witness]}


def check_golly(evidence, trace):
    verify_endpoint("LLLRL", evidence["from_blank"])
    path = ROOT / evidence["seed"]
    assert sha(path) == evidence["seed_sha256"]
    state = json.loads(path.read_text())
    x, y, h, ant = state["head"]
    assert state["rule"] == "LLLRL" and ant == 1 and state["step"] == 8817704078
    board = {(a,b): c for a,b,c in state["cells"]}
    left, right, bottom, top = evidence["crop_bounds_xmin_xmax_ymin_ymax"]
    for k in range(2):
        for row in trace:
            color = board.get((x,y), 0)
            assert (x,y,h,color) == (int(row["x"])+2*k,int(row["y"])-2*k,int(row["incoming_heading"]),int(row["read"]))
            assert left < x < right and bottom < y < top
            h = (h + (1 if state["rule"][color] == "R" else -1)) % 4
            board[x,y] = (color+1) % 5
            a,b = DELTAS[h]
            x += a
            y += b
    final = evidence["continuation"]
    state.update(step=state["step"]+664, head=[x,y,h,1],
                 cells=sorted(([a,b,c] for (a,b),c in board.items() if c), key=lambda r:(r[1],r[0])))
    assert final["step"] == state["step"] and final["head"] == state["head"][:3] and final["nonzero_cells"] == len(state["cells"])
    encoded = (json.dumps(state, sort_keys=True, separators=(",", ":"))+"\n").encode()
    assert hashlib.sha256(encoded).hexdigest() == final["canonical_sha256"]


def verify(replay=None, forward=None):
    cert = json.loads((FOLDER / "certificate.json").read_text())
    assert sha(FOLDER / "mcnamara-recheck.csv") == cert["mcnamara_csv_sha256"]
    source, = read_rows(FOLDER / "mcnamara-recheck.csv")
    assert (source["rule"],int(source["period"]),-int(source["dx"]),-int(source["dy"]),int(source["onset"])) == (
        "RRRLR",332,2,-2,cert["path_onset"])
    catalogue = {r["rule"]:r for r in read_rows(DATA / "highways.csv")}
    members = {r["rule"]:r for r in read_rows(DATA / "shape-members.csv")}
    by_rule = cert["literal_trace_sha256"]
    times = [cert[k] for k in ("path_onset", "pose_onset", "full_onset")]
    geometry = cert["geometry"]
    first = read_rows(DATA / "traces/LLLRL.csv")
    points = [(int(r["x"]),int(r["y"])) for r in first]
    turns = "".join("LLLRL"[int(r["read"])] for r in first)
    sid, tid = draw_id(edge_pattern(turns)), digest(shape_word(turns))
    assert (sid, tid) == (geometry["shape_id"], geometry["traversal_id"])
    assert len(edge_pattern(turns)[2]) == 24 and edge_pattern(turns)[:2] == (1,1)
    prefix, witness = required_opening(points, turns, 2, -2)
    assert witness == geometry["opening_witness"]
    assert len(prefix) == 27 and prefix == geometry["volunteer_prefix"]
    spellings = ["L"+"".join(t) for n in range(16) for t in itertools.product("LR",repeat=n)]
    possible = [s for s in spellings if (s*len(prefix)).startswith((prefix,prefix.translate(MIRROR)))]
    assert possible == cert["compatible_l_first_words_through_length_16"] == list(by_rule)
    assert len(set(by_rule.values())) == 3
    for w in possible:
        row = catalogue[w]
        path = DATA / "traces" / (w+".csv")
        trace = read_rows(path)
        assert all((r["x"],r["y"],r["incoming_heading"]) == (s["x"],s["y"],s["incoming_heading"]) for r,s in zip(first,trace,strict=True))
        assert "".join(w[int(r["read"])] for r in trace) == turns
        assert sha(path) == by_rule[w] and (ROOT / row["image"]).is_file() and row["image"] == cert["plate"]
        assert [int(row[k]) for k in ("path_onset","pose_onset","full_onset")] == times
        assert (members[w]["shape_id"],members[w]["traversal_id"]) == (sid,tid)
        if replay:
            result = subprocess.run([replay.resolve(),w,"332","2","-2",str(cert["certified_from"])],
                                    check=True,capture_output=True)
            assert result.stdout == path.read_bytes()
            assert result.stderr.decode().split() == ["onsets", *map(str,times)]
    for w in geometry["previous_members"]:
        ref = catalogue[w]["trace_rule"]
        earlier = "".join(ref[int(e["read"])] for e in read_rows(DATA / "traces" / (ref+".csv")))
        assert common_strip_match(turns,earlier) and shape_word(earlier) != shape_word(turns)
    assert sha(FOLDER / "volunteer-records.csv") == cert["numbered_csv_sha256"]
    reports = read_rows(FOLDER / "volunteer-records.csv")
    assert len({v["number"] for v in reports}) == len(reports) == geometry["numbered_rows"]
    for r in reports:
        actual = format(int(r["number"]),"b")[::-1].translate(str.maketrans("01","LR"))
        assert actual == r["word"] and int(r["id"]) in geometry["compatible_ids"]
        assert (r["period"],r["major"],r["minor"],abs(int(r["winding"]))) == ("332","2","2",54)
        assert not (actual*len(prefix)).startswith((prefix,prefix.translate(MIRROR)))
    for name, stats in geometry["sample_files"].items():
        with gzip.open(DATA / "shape-review" / name, "rt") as stream:
            total = compatible = 0
            for row in csv.DictReader(stream):
                total += 1
                if len(row["turns"]) % 332 == 0:
                    compatible += 1
                    assert shape_word(row["turns"]) != shape_word(turns)
        assert (total,compatible) == (stats["rows"],stats["possible_periods"])
    check_golly(cert["golly"], first)
    if forward:
        result = json.loads(subprocess.check_output([forward.resolve()]))
        assert result["onsets"] == [times]*3
        assert result["seed"] == json.loads((ROOT / cert["golly"]["seed"]).read_text())
        encoded = (json.dumps(result["end"],sort_keys=True,separators=(",",":"))+"\n").encode()
        assert hashlib.sha256(encoded).hexdigest() == cert["golly"]["continuation"]["canonical_sha256"]
    print("Period 332: three literal certificates, 27 forced turns, 24 edges per repeat, two Golly checks.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay",type=Path,help="recompute all three blank-start ray proofs with the compiled replay.cpp")
    parser.add_argument("--forward",type=Path,help="independent compiled check_period332_forward.c")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify(args.replay, args.forward)
