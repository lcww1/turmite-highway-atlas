"""Evidence for the eight-trillion follow-up, separate from the seven earlier replays."""
import json
from collections import Counter
from html import escape

from build_coverage import csv_text, records

PIN = "76131091b5aac8055859e7e30ff68fbef38f8d1f"
BASE = f"https://github.com/lcww1/turmite-field-atlas/blob/{PIN}/data/short-sweep/eight-trillion/"
LIVE = "https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/eight-trillion/"
PROOFS = "https://github.com/lcww1/turmite-lean/tree/b778a82591a37b917489a9938c323fc2fde68c0d/studies/eight-trillion/"
SIXTEEN = "LRLLLLLLLLLLLLRL"
TRIAL_FIELDS = "id word outcome period dx dy path pose full terminal_clock".split()
CLASSES = {"prior_target": "Target by 1B", "prior_drawing": "Same drawing by 1B",
           "prior_other": "Other by 1B", "later_drawing": "Same drawing after 1B",
           "later_other": "Other after 1B", "finite": "Open at 10B"}


def check_entries(rows):
    assert len(rows) == len({r["word"] for r in rows}) == 384
    assert len({r["word"][:32] for r in rows}) == 48
    assert Counter(r["outcome"] for r in rows) == dict(zip(CLASSES, [2, 10, 185, 12, 60, 115]))
    for r in rows:
        assert len(r["word"]) == 35 and set(r["word"]) == {"L", "R"}
        if r["outcome"] == "finite":
            assert int(r["terminal_clock"]) == 10**10 and not r["period"]
        else:
            assert int(r["path"]) < int(r["pose"]) <= int(r["full"]) < int(r["terminal_clock"])
            assert (int(r["terminal_clock"]) <= 10**9) == r["outcome"].startswith("prior")
    trial = next(r for r in rows if r["id"] == "21-3")
    assert [int(trial[k]) for k in ("period", "dx", "dy", "path", "pose", "full")] == [
        197076, -192, 192, 23377535, 23377536, 23377536]


def collect(root):
    observations = []

    def add(w, clock, study, label, file, line):
        observations.append(dict(rule=w, moves=clock, study=study, outcome=label, source=f"{file}#L{line}"))

    file = "depth/analysis/tables/endpoint.csv"
    for line, r in enumerate(records(root / file), 2):
        if r["horizon"] in {"4", "8"}:
            assert r["regime"] == "compact"
            add(r["rule"], r["clock"], "depth", r["regime"], file, line)
    file = "census/derived/census.csv"
    for line, r in enumerate(records(root / file), 2):
        add(r["rule"], r["clock"], "census", r["label"], file, line)
    file = "census/followup/endpoints.csv"
    for line, r in enumerate(records(root / file), 2):
        if r["end"] == "1000000000000":
            add(r["rule"], r["end"], "delay", r["label"], file, line)
    file = "squares/data/entrances.csv"
    for line, r in enumerate(records(root / file), 2):
        if len(r["word"]) <= 16:
            add(r["word"], r["t"], "squares", "square control", file, line)
    first = next(r for r in records(root / "squares/data/primary-extents.csv") if r["north"] == "32")
    assert (first["t"], first["area"]) == ("124255940", "3884")
    assert SIXTEEN in (root / "sixteen/README.md").read_text()
    trials = [{key: r[key] for key in TRIAL_FIELDS} for r in records(root / "entry/outcomes.csv")]
    for r in trials:
        if r["outcome"] == "finite":
            assert (r["period"], r["path"]) == ("0", "-1")
            for key in ("period", "dx", "dy", "path", "pose", "full"):
                r[key] = ""
    check_entries(trials)
    witness = json.loads((root / "entry/long-period/verified.json").read_text())
    assert witness["word"] == next(r["word"] for r in trials if r["id"] == "21-3")
    observations.sort(key=lambda a: (len(a["rule"]), a["rule"], int(a["moves"]), a["study"]))
    return {"follow-up.csv": csv_text(observations[0].keys(), observations),
            "entry.csv": csv_text(TRIAL_FIELDS, trials)}


def trial_table(data):
    rows = list(records(data / "entry.csv"))
    check_entries(rows)

    def row(r):
        values = [r["id"], r["word"], CLASSES[r["outcome"]]]
        for col in ("period", "dx", "dy", "path", "pose", "full", "terminal_clock"):
            values.append(f'{int(r[col]):,}' if r[col] else "—")
        return '<tr id="trial-' + escape(r["id"]) + '">' + "".join(
            f"<td>{escape(s)}</td>" for s in values) + "</tr>"

    return f"""<details id="trials"><summary>Look up a trial among all 384 blank starts</summary>
<p>Each row names a parent and one of its eight endings. The target is the same cyclic turn order up to phase and reflection. A shared drawing can use a different order. An open row reached the ten-billion limit.</p>
<label for="query">Trial, rule, outcome or period</label> <input type="search" id="query" placeholder="21-3 or 197076">
<output id="found" for="query">384 of 384</output>
<div class="sr-scroll" style="max-height:30rem;overflow:auto" tabindex="0" role="region" aria-label="35-letter trials">
<table><thead><tr><th>Trial</th><th>Rule</th><th>Outcome</th><th>Period</th><th>East</th><th>North</th><th>Path</th><th>Pose</th><th>Full</th><th>Stop</th></tr></thead>
<tbody>{''.join(map(row, rows))}</tbody></table></div></details>
<script src="entry.js"></script>"""


def section(data):
    return f"""<h2 id="entry">Which walks reach the 272-turn highway?</h2>
<p>Starting from <a href="#LLRLRRLRLRR">the eleven-letter example</a>, the follow-up tested 384 longer words. Two followed the target order by a billion moves. Of the 187 walks still eligible then, 72 took other highways and 115 remained open at ten billion. With no later target entries, the proposed predictors could not be ranked.</p>
<p><a href="{LIVE}#entry">Entry test and interventions</a> · <a href="data/sweep/entry.csv">All outcomes (CSV)</a> · <a href="{BASE}entry/exits.md">Selected traces</a></p>
{trial_table(data)}
<h3 id="long-period">Trial 21-3 · 197,076 moves per repeat</h3>
<p>This competing route begins repeating at 23,377,535 moves. The heading and read colour settle one move later. Each repeat carries the ant 192 cells west and 192 north. These 35-letter trials are outside the coverage table for lengths 1–16.</p>
<a href="{BASE}entry/long-period/README.md"><img class="comparison" loading="lazy" src="data/sweep/route-197076.png" alt="Trial 21-3 from blank through two translated periods, with the progress and departure counts inside a repeat."></a>
<p><a href="{BASE}entry/long-period/README.md">Proof and geometry</a> · <a href="{LIVE.replace('studies/', 'data/')}entry/long-period/period.csv.gz">One full period (CSV, gzip)</a></p>
<h2 id="family">One word, infinitely many least periods</h2>
<p>On a blank grid <a href="index.html#LLRLRRLR">LLRLRRLR</a> builds a highway of period 1,000. With finitely many initial colours set in advance, it can instead realise every least period <strong>272 + 64k</strong> for integers k ≥ 0. Each extra strip adds 64 moves while preserving the shift two west and two north. The proof extends to every nonempty word whose infinite repetition starts LLRLRRLRL. Prepared starts have their own count, separate from the blank survey.</p>
<p><a href="{LIVE}#construction">Insert a strip and step through a period</a> · <a href="{PROOFS}highway">Lean construction and minimality proof</a></p>"""
