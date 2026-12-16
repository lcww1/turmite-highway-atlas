"""Read the independent replication without changing any earlier observation clocks."""
from collections import Counter
from pathlib import Path
from build_coverage import csv_text, records

PIN = "903c2f787572c5910269fe02a933e511c33c0910"
BASE = f"https://github.com/lcww1/turmite-field-atlas/blob/{PIN}/data/short-sweep/"
LIVE = "https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/replication/"
LEAN = "https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/"
GITHUB = "https://github.com/lcww1/turmite-highway-atlas/tree/main/data/sweep/"
EXIT = "LRRLRLLR"
GUARD = "LRLRLRRL"
SQUARES = {
    "LLLRLLLLLLLLLR": ("512,319", "⅛", "replication/gap-four/SQUARE.md#the-second-blank-square-at-length-14"),
    "LLLRLLLLLLLLLLR": ("519,304", "⅛", "replication/gap-four/SQUARE.md#a-third-square-with-the-same-block-costs-but-different-clocks"),
    "LRRRLRRRRRRRRRR": ("12,434,411", "⅛", "replication/gap-four/SQUARE.md"),
}


def collect(folder, add):
    src = folder / "replication"
    items = []
    for file, study in [("reserve/analysis/tables/stops.csv", "reserve"), ("gap-four/tables/panel.csv", "gap-four")]:
        for line, row in enumerate(records(src / file), 2):
            w = row["rule"]
            if study == "reserve":
                stop = row["clock"]
                outcome = {"verified_highway":"highway", "complete":"compact",
                           "cell_guard":"site limit"}[row["status"]]
            else:
                stop = row["final_t"]
                outcome = "expanding square" if w in SQUARES else row["label"] or row["outcome"]
            items.append(dict(rule=w, moves=stop, study=study, outcome=outcome, source=f"{file}#L{line}"))
    check(items)
    stops = {r["rule"]: int(r["moves"]) for r in items}
    events = list(records(src / "exit/cycle.csv"))
    onsets = {r["test"]: int(r["first"]) for r in records(src / "exit/onsets.csv")}
    trace = []
    for i,r in enumerate(events):
        assert int(r["phase"]) == i and int(r["clock"]) == onsets["full"] + i
        trace.append(tuple(int(r[k]) for k in ("x","y","incoming_heading","read")))
    assert len(trace) == 1580 and sum(int(r["first_on_stable_period"]) for r in events)==196
    assert onsets == {"path":3623949267462, "pose":3623949267463, "full":3623949267463}
    add(EXIT, len(trace), 8, -8, onsets["path"], onsets["pose"], onsets["full"],
        stops[EXIT], "replication/exit/README.md", trace)
    return csv_text(items[0].keys(),items)


def check(items):
    by_rule = {r["rule"]:r for r in items}
    assert len(items)==len(by_rule)==98
    assert Counter(r["study"] for r in items)=={"reserve":69, "gap-four":29}
    assert Counter(r["outcome"] for r in items if r["study"]=="reserve")=={
        "highway":1, "site limit":1, "compact":67}
    assert int(by_rule[EXIT]["moves"])==3623952824064
    assert int(by_rule[GUARD]["moves"])==7967981613824
    assert all(int(by_rule[w]["moves"])==10**11 for w in SQUARES)


def entry():
    files = GITHUB.replace("/tree/", "/blob/")
    return f"""<h2 id="multiplicity">How many highways can one word have?</h2>
<p>Start <a href="index.html#LLRLRRL"><code>LLRLRRL</code></a> on a blank grid and its highway has period 296. Paint finitely many cells first and the same word admits at least <strong>4<sup>n</sup> cyclic turn orders at each of two least periods, 168 + 64n and 216 + 64n</strong>, for every integer n ≥ 0. At n = 10 this gives at least 1,048,576 orders at period 808 and as many again at 856.</p>
<p>Each choice inserts excursions into rows with matching entrances and exits. Their order can be recovered from the turns, even if a period is cut at a different starting point. The theorem holds whenever the repeated word starts with <code>LLRLRRLLL</code>. This includes <code>LLRLRRLL</code>, a candidate in <a href="https://arxiv.org/pdf/2409.10124#page=8">Gajardo, Lutfalla and Rao</a>. The starting colours can depend on the order. This count gives no frequency on blank or random starts.</p>
<p><strong><a href="data/sweep/seeded/explorer.html">Choose an order and step through the highway →</a></strong> · <a href="{GITHUB}seeded">Construction and seed generator</a> · <a href="{LEAN}seeded">Lean proof</a></p>
<h3 id="inventory">From the inventory to the construction</h3>
<p>All 1,174 fifteen-letter and 2,219 sixteen-letter reports passed an independent audit. Before the new exit, 8,475 positive coverage rows yielded 3,225 cyclic orders. Of these, 81 work with prepared starts of <code>LLRLRRL</code>. Joining compatible parts first gave 79,546 orders, then a larger finite graph certified 2,962,074,298. Those counts overlap the infinite construction.</p>
<p><a href="data/sweep/inventory/out/explorer.html">Browse the first 79,546 paths</a> · <a href="{GITHUB}inventory">Transfer test and replay evidence</a> · <a href="{GITHUB}seeded/proof">Count the larger graph</a></p>
<h3 id="giants">One more L, three very different periods</h3>
<p>The words <a href="fifteen.html#LLRLRRLRRRLLLLL">LLRLRRLRRRLLLLL</a>, <a href="sixteen.html#LLRLRRLRRRLLLLLL">LLRLRRLRRRLLLLLL</a> and <code>LLRLRRLRRRLLLLLLL</code> have blank periods of 34,911,892, 1,769,928 and 320,374,420. The last confirms an earlier volunteer report and lies beyond the coverage table. With prepared starts, the longest word can follow all three routes.</p>
<a href="{files}inventory/Giants.md"><img class="comparison" loading="lazy" src="data/sweep/inventory/out/giant-margins.png" alt="Margins and spatial repeats of the two shorter giant highways."></a>
<p><a href="{files}inventory/Giants.md">Compare the three paths and the first differing reads</a> · <a href="data/sweep/inventory/out/third-giant.png">See the change in the 17-letter drawing</a></p>"""
