"""Verify the v1.2.0 comparison against the v1.1.0 plates and the dated map extracts."""
import argparse
import csv
import gzip
import hashlib
import itertools
import json
import subprocess
from pathlib import Path

from shape_geometry import DELTAS, MIRROR, edge_pattern, shape_word
from verify_shapes import common_strip_match, read_rows

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
SHORT = DATA / "short-rules"
SOURCE_REVISION = "https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/"


def literal(number):
    turns = format(number, "b")[::-1].translate(str.maketrans("01", "LR"))
    return turns if turns.startswith("L") else turns.translate(MIRROR)


def source_row(checkout, url):
    assert url.startswith(SOURCE_REVISION)
    path, line = url.removeprefix(SOURCE_REVISION).split("#L")
    with (checkout / path).open() as f:
        reader = csv.DictReader(f, delimiter="\t" if path.endswith(".tsv") else ",")
        return next(itertools.islice(reader, int(line) - 2, None))


def verify_source(checkout, row, turns):
    cycle = source_row(checkout, row["reported_cycle_source"])
    assert cycle["rule"] == row["reported_rule"] and shape_word(cycle["highway_word"]) == shape_word(turns)
    report = source_row(checkout, row["reported_source"])
    assert report["rule"] == row["reported_rule"]
    if "P" in report:
        assert report["ok"] == "True"
        fields = ("P", "dx", "dy", "onset")
    else:
        fields = ("run1e9_period", "run1e9_dx", "run1e9_dy", "run1e9_onset")
    assert [report[k] for k in fields] == [row[k] for k in
        ("reported_period", "reported_mirrored_dx", "reported_mirrored_dy", "reported_path_onset")]


def verify_endpoint(word, endpoint):
    x = y = heading = 0
    cells = {}
    for _ in range(endpoint["step"]):
        read = cells.get((x, y), 0)
        heading = (heading + (1 if word[read] == "R" else -1)) % 4
        cells[x, y] = (read + 1) % len(word)
        dx, dy = DELTAS[heading]
        x += dx
        y += dy
    support = [[a, b, s] for (a, b), s in cells.items() if s]
    support.sort(key=lambda cell: (cell[1], cell[0]))
    assert [x, y, heading] == endpoint["head"] and len(support) == endpoint["nonzero_cells"]
    state = dict(format="turmite-golly-state-v1", rule=word, step=endpoint["step"],
                 head=[x, y, heading, 1], cells=support)
    encoded = json.dumps(state, sort_keys=True, separators=(",", ":")) + "\n"
    assert hashlib.sha256(encoded.encode()).hexdigest() == endpoint["canonical_sha256"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", type=Path, help="compiled tools/replay.cpp")
    parser.add_argument("--mcnamara", type=Path, help="checkout of the cited source revision")
    parser.add_argument("--november-map", type=Path, help="original compressed 510M.csv.gz")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    catalogue = {r["rule"]: r for r in read_rows(DATA / "highways.csv")}
    additions = {r["rule"]: r for r in read_rows(SHORT / "comparisons.csv")}
    endpoints = json.loads((SHORT / "golly-endpoints.json").read_text())["endpoints"]
    mapping = read_rows(SHORT / "volunteer-map.csv")
    assert [int(r["number"]) for r in mapping] == list(range(1, 256))
    positives = {}
    for row in mapping:
        w = literal(int(row["number"]))
        assert w == row["literal"] and row["june_2023"] == row["september_2026"] == row["november_2026"]
        if int(row["november_2026"]) > 1:
            positives[w] = row
    assert len(positives) == 43 and positives.keys() == {w for w,r in catalogue.items() if len(w) <= 8 and int(r["volunteer_id"]) > 1}
    assert len(additions) == 30 and additions.keys() == endpoints.keys() and additions.keys() <= positives.keys()
    if args.november_map:
        digest = hashlib.sha256()
        with args.november_map.open("rb") as f:
            for block in iter(lambda: f.read(1 << 20), b""):
                digest.update(block)
        assert digest.hexdigest() == "d12c63625037bfb1639b42d3002a302227ddcbfb4b923aaed5eed52bf68d18b1"
        with gzip.open(args.november_map, "rt") as f:
            assert [line.strip() for line in itertools.islice(f, 255)] == [r["november_2026"] for r in mapping]
    proof_records = json.loads((DATA / "proof-records.json").read_text())
    # The v1.2.0 comparison uses the plates present in that edition.
    historic = [r for r in proof_records if r.get("edition", "v1.2.0") == "v1.2.0"]
    reps = {catalogue[r["rule"]]["trace_rule"] for r in historic}
    words = {}
    footprints = {}
    traversals = {}
    def sorted_words(names):
        return sorted(names, key=lambda w: (len(w), w))

    new_words = sorted_words(additions)
    records = {r["rule"]: r for r in historic
               if r["kind"] == "Blank-start forward-ray certificate"}
    assert records.keys() == additions.keys()
    for w in sorted_words(reps - additions.keys()) + new_words:
        trace = DATA / "traces" / (w + ".csv")
        words[w] = "".join(w[int(r["read"])] for r in read_rows(trace))
        edge = edge_pattern(words[w])
        cycle = shape_word(words[w])
        if w not in additions:
            footprints.setdefault(edge, w)
            traversals.setdefault(cycle, w)
            continue
        if w == new_words[0]:
            old_edges, old_cycles = set(footprints), set(traversals)
            assert (len(old_edges), len(old_cycles)) == (54, 129)
        row, literal_row = catalogue[w], additions[w]
        assert all(row[k] == literal_row[k] for k in ("path_onset", "pose_onset", "full_onset", "least_period", "dx", "dy"))
        rep = footprints.setdefault(edge, w)
        assert rep == literal_row["drawing_representative"] and common_strip_match(words[w], words[rep])
        assert traversals.setdefault(cycle, w) == literal_row["traversal_representative"]
        assert (edge not in old_edges) == (literal_row["drawing_first_edition"] == "v1.2.0")
        assert (cycle not in old_cycles) == (literal_row["traversal_first_edition"] == "v1.2.0")
        assert [edge[0], edge[1], len(edge[2])] == [int(literal_row[k]) for k in
                ("spatial_repeat_major", "spatial_repeat_minor", "edges_per_spatial_repeat")]
        assert literal_row["volunteer_number"] == row["volunteer_number"] == positives[w]["number"]
        assert literal_row["volunteer_highway_id"] == row["volunteer_id"] == positives[w]["november_2026"]
        assert literal_row["reported_rule"] == w.translate(MIRROR)
        assert literal_row["reported_path_onset"] == row["path_onset"] and literal_row["reported_period"] == row["least_period"]
        assert (-int(row["dx"]), -int(row["dy"])) == tuple(int(literal_row[k]) for k in ("reported_mirrored_dx", "reported_mirrored_dy"))
        assert records[w]["trace_sha256"] == hashlib.sha256(trace.read_bytes()).hexdigest()
        assert records[w]["certified_from"] == int(literal_row["certified_from"])
        assert endpoints[w]["step"] == min(100000, int(row["full_onset"]) + int(row["least_period"]))
        verify_endpoint(w, endpoints[w])
        if args.mcnamara:
            verify_source(args.mcnamara, literal_row, words[w])
        if args.replay:
            check = subprocess.run([args.replay.resolve(), w, row["least_period"], row["dx"], row["dy"],
                                    literal_row["certified_from"]], capture_output=True, check=True)
            assert check.stdout == trace.read_bytes(), w
            assert check.stderr.decode().split() == ["onsets", row["path_onset"], row["pose_onset"], row["full_onset"]], w
    assert (len(reps), len(footprints), len(traversals)) == (212, 64, 144)
    print("43 mapped short highways, 30 added rules, 10 added drawings, 15 added traversals, 30 Golly endpoints.")


if __name__ == "__main__":
    main()
