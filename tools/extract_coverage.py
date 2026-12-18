"""Extract the edition's evidence from the frozen research and upstream checkouts.

Run with --research-root PATH to rebuild the portable inputs to build_coverage.py.
Private raw survey logs are identified by their checksums and exported as measurements.
"""
import argparse
import csv
import gzip
import hashlib
import json
import re
from itertools import islice
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MIRROR = str.maketrans("LR", "RL")
MC = "https://github.com/timClicks/turmite-autoresearch/blob/a9dfa4db41fd804621538207b652c955bd8db982/"
FIELD = "https://github.com/lcww1/turmite-field-atlas/blob/11ff557aebfa260874ea5ba09239b58dd495a013/"


def rows(path):
    with path.open(newline="") as stream:
        yield from csv.DictReader(stream)


def write(path, fields, values):
    with path.open("w", newline="") as stream:
        out = csv.writer(stream, lineterminator="\n")
        out.writerow(fields.split())
        out.writerows(values)


def extract(research, output):
    output.mkdir(parents=True, exist_ok=True)
    lean = research / "Workspaces/lean-research/2026-11-19"
    upstream = lean / "so/work/upstream"
    proofs = lean / "consider-the-deep-highway-survey-results/outputs"
    field = research / "Workspaces/turmite-field-atlas"
    deep = research / "deep-highway-survey"
    review = deep / "phase-02-closure-review-20261118/reports"
    source_files = {}

    def register(path, key, url=None):
        with path.open("rb") as stream:
            digest = hashlib.file_digest(stream, "sha256").hexdigest()
        source_files[key] = {"sha256": digest}
        if url:
            source_files[key]["url"] = url
        return path

    sources = json.loads((ROOT / "data/shape-review/search.json").read_text())["sources"]
    maps = []
    for path, source in zip([lean / "so/work/priority/rules-2023.gz", lean / "so/work/priority/rules-2026.gz",
                             research / "highway-shape-review-20261210/inputs/510M.csv.gz"], sources[2:5], strict=True):
        key = source["url"].split("/")[-1]
        register(path, key, source["url"])
        assert source_files[key]["sha256"] == source["sha256"]
        with gzip.open(path, "rt") as stream:
            values = list(map(int, islice(stream, 65535)))
        assert len(values) == 65535
        maps.append(values)
    write(output / "assignments.csv", "number june_2023 september_2026 november_2026",
          ((i, *values) for i, values in enumerate(zip(*maps, strict=True), 1)))
    ids = {n for values in maps for n in values if n > 1}
    desc = research / "highway-shape-review-20261210/inputs/highways.csv.gz"
    register(desc, "highways.csv.gz", sources[0]["url"])
    assert source_files["highways.csv.gz"]["sha256"] == sources[0]["sha256"]
    with gzip.open(desc, "rt") as stream:
        descriptors = [line.split() for line in stream if int(line.split(None, 1)[0]) in ids]
    assert {int(row[0]) for row in descriptors} == ids
    write(output / "descriptors.csv", "id period major minor winding", descriptors)

    measurements = []
    for path, kind in [(upstream / "research-outputs/data-papers/rule-census/rule_census.csv", "census"),
                       (upstream / "experiments/archive/2026-10-highway-decider/results/decide_all.csv", "rectangle")]:
        key = path.relative_to(upstream).as_posix()
        register(path, key, MC + key)
        for line, a in enumerate(rows(path), 2):
            word = a["rule"].translate(MIRROR)
            if kind == "rectangle":
                if a["ok"] == "True":
                    measurements.append((word, kind, a["t"], "", a["P"], -int(a["dx"]), -int(a["dy"]), key, line))
            else:
                for prefix in ("sweep", "conf", "run1e9"):
                    period = a[prefix + "_period"]
                    if prefix == "conf" and a["conf_confirmed"] != "true":
                        continue
                    steps = a.get(prefix + "_steps", "")
                    if steps or period:
                        measurements.append((word, prefix, steps, a.get(prefix + "_stop", ""), period,
                                             -int(a[prefix + "_dx"]) if period else "",
                                             -int(a[prefix + "_dy"]) if period else "", key, line))
    patterns = ("archive/2026-10-late-highway-board-check/results/recheck/*.csv",
                "active/2026-11-late-highway-1e8-board-check/results/recheck_65536/*.csv",
                "archive/2026-10-late-highway-board-check/results/control_65536.csv",
                "archive/2026-10-b5-late-highways/results/confirm_p17552_grid65536.csv")
    long_runs = "archive/2026-10-highways-unresolved-rules-1e10-1e11/results/"
    patterns += (long_runs + "h1e10/chunk_*.csv", long_runs + "h1e11/chunk_*.csv")
    for pattern in patterns:
        run_kind = "long_sweep" if pattern.startswith(long_runs) else "board_recheck"
        paths = sorted((upstream / "experiments").glob(pattern))
        assert paths, pattern
        for path in paths:
            key = path.relative_to(upstream).as_posix()
            register(path, key, MC + key)
            for line, a in enumerate(rows(path), 2):
                period = a["period"]
                measurements.append((a["rule"].translate(MIRROR), run_kind, a["steps"], a["stop"], period,
                                     -int(a["dx"]) if period else "", -int(a["dy"]) if period else "", key, line))
    # This later certificate uses the literal L-first word in y-down coordinates.
    key = "experiments/archive/2026-12-05-llrlrl-highway/results/blank-start.txt"
    url = "https://github.com/timClicks/turmite-autoresearch/blob/9f933d66bcbdf405a81095a7c95a655773cf95b4/" + key
    filename = "llrlrl-blank-start.txt"
    path = register(ROOT / "data/coverage/evidence" / filename, key, url)
    assert source_files[key]["sha256"] == "ada63edece5cb428d4d9339514101885458c6f2a428506ab37e02a52d85ed642"
    lines = path.read_text().splitlines()
    match = re.fullmatch(r"(LLRLRL) by t=(\d+): \((-?\d+),(-?\d+)\) heading 0 -> \((-?\d+),(-?\d+)\) heading 0", lines[0])
    assert match
    word, clock, x0, y0, x1, y1 = match.groups()
    dx, dy = int(x1) - int(x0), int(y0) - int(y1)
    turns = "".join(word[int(index)] for index in lines[3])
    period = len(turns)
    assert period == 220 and all(turns != turns[:p] * (period // p) for p in range(1, period) if period % p == 0)
    measurements.append((word, "forward_footprint", clock, "", period, dx, dy, key, 1))
    if (output / filename).resolve() != path.resolve():
        (output / filename).write_bytes(path.read_bytes())
    write(output / "mcnamara.csv", "rule record clock stop period dx dy source source_line", sorted(measurements))

    endpoints = field / "data/blank-start-100000.csv"
    register(endpoints, "field/blank-start-100000.csv", FIELD + "data/blank-start-100000.csv")
    field_clocks = {a["rule"]: 100000 for a in rows(endpoints)}
    assert len(field_clocks) == 65535
    late = field / "data/late-highways/survey.csv"
    register(late, "field/late-highways/survey.csv", FIELD + "data/late-highways/survey.csv")
    frontier = {a["word"]: int(a["deepest_search"]) for a in rows(late)}
    extreme = field / "data/300t/field.json"
    register(extreme, "field/300t/field.json", FIELD + "data/300t/field.json")
    a = json.loads(extreme.read_text())
    field_clocks[a["rule"]] = a["moves"]
    lap = field / "data/llrr-mirrored-lap/lap.json"
    register(lap, "field/llrr-mirrored-lap/lap.json", FIELD + "data/llrr-mirrored-lap/lap.json")
    a = json.loads(lap.read_text())
    field_clocks[a["rule"]] = a["end"]
    checkpoints = field / "data/long-run-checkpoints.json"
    register(checkpoints, "field/long-run-checkpoints.json", FIELD + "data/long-run-checkpoints.json")
    field_clocks["LLLLRRRR"] = max(a["slowPhysicalStep"] for a in json.loads(checkpoints.read_text()))
    history_path = register(deep / "inputs/catalogue.jsonl", "survey/historical-catalogue.jsonl")
    events = []
    with history_path.open() as stream:
        for line in stream:
            a = json.loads(line)
            if a["reported_blank_highway"]:
                for log in a["evidence"]:
                    for event in log["events"]:
                        if "highway detected" in event:
                            events.append((a["rule"], event, log["sha256"]))
    write(output / "historical-reports.csv", "rule event log_sha256", sorted(set(events)))

    primary = register(review / "cumulative-case-coverage.csv", "survey/phase2-cumulative.csv")
    phase3 = register(deep / "phase-03-balanced-20261118/runs/main/coverage.json", "survey/phase3-coverage.json")
    extensions = json.loads(phase3.read_text())
    later = {a["rule"]: a["depth"] for a in extensions}
    assert len(later) == len(extensions)
    clocks = []
    for a in rows(primary):
        w = a["rule"]
        assert a["start_class"] == "blank_zero_origin_north_state1_step0"
        clocks.append((w, field_clocks[w], a["new_primary_depth"], a["status"], later.get(w, ""),
                       a["historical_scalar_depth"], frontier.get(w, "")))
    assert len(clocks) == len({v[0] for v in clocks}) == 65535
    write(output / "search-clocks.csv", "rule field_endpoint phase2_depth phase2_status phase3_depth historical_depth frontier_depth", clocks)
    windows = []
    schedule = register(review / "phase2-detector-intervals.json", "survey/phase2-detector-intervals.json")
    runs = [("phase2", a["rule"], a) for a in json.loads(schedule.read_text())["intervals"]]
    runs.extend(("phase3", a["rule"], interval) for a in extensions for interval in a["detector_intervals"])
    for phase, word, a in runs:
        if a["max_period"] > 4096:
            windows.append((word, phase, a["start"], a["reliable_from"], a["end"], a["max_period"]))
    base = register(review / "baseline-long-period-coverage.json", "survey/baseline-long-period-coverage.json")
    for a in json.loads(base.read_text()):
        assert a["exit"] == 0
        windows.append((a["rule"], "baseline", a["start"], a["detector_fully_primed_after"], a["end"], a["period_ceiling"]))
    write(output / "extended-period-windows.csv", "rule phase start reliable_from end max_period", sorted(set(windows)))

    exclusions = collect_exclusions(proofs, register)
    write(output / "non-highway-roster.csv", "rule family source source_line receipt_or_batch", sorted(set(exclusions)))
    (output / "sources.json").write_text(json.dumps(source_files, indent=2, sort_keys=True) + "\n")


def collect_exclusions(proofs, register):
    """Use the same extraction for a research archive or a standalone checkout."""
    exclusions = []
    def roster(name, field_name, family, keep=None, id_field=None):
        path = register(proofs / name, "proofs/" + name)
        for line, a in enumerate(rows(path), 2):
            if keep is None or keep(a):
                for word in a[field_name].split():
                    exclusions.append((word, family, name, line, a.get(id_field, "") if id_field else ""))
    roster("phase-hunt/atlas-status-all.csv", "atlas_rule", "clockwise square",
           lambda a: a["clockwise_square_established"] == "1", "prior_certificate_batch")
    for name, field_name, receipt in [("east-atlas", "literal", "proof_set"), ("east-complete", "word", "closure_sha256"),
                                       ("east-residual", "rule", "corollary_receipt_sha256")]:
        roster(name + "/certified-rules.csv", field_name, "east square", id_field=receipt)
    for name, key in [("clock-squares/certified-circuits.csv", "atlas_word"),
                      ("square-atlas/certified-openings.csv", "members"), ("square-search/certified-matches.csv", "atlas_word")]:
        roster(name, key, "clockwise square")
    roster("atlas-growth/certified-rules.csv", "rule", "widening strip")
    key = "llrll-captures/nanoda/root-inspection.json"
    inspection = json.loads(register(proofs / key, "proofs/" + key).read_text())
    closure_digest = next(value for key, value in inspection.items() if "sha256" in key and isinstance(value, str))
    assert len(closure_digest) == 64 and inspection["named_theorems"] == 16
    name = "llrll-captures/independent-endpoints.json"
    for a in json.loads(register(proofs / name, "proofs/" + name).read_text()):
        exclusions.append((a["word"], "east square", name, "", closure_digest))
    register(proofs / "llrll-captures/README.txt", "proofs/llrll-captures/README.txt")
    return exclusions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--research-root", type=Path, required=True)
    parser.add_argument("--output", type=Path, default=ROOT / "data/coverage/evidence")
    options = parser.parse_args()
    extract(options.research_root, options.output)
