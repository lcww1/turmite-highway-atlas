"""Format current headline counts from the same rows as the downloadable ledger."""
from collections import Counter
import csv
from datetime import date
import json
from pathlib import Path
import re
from html import escape

from page_jump import insert_controls

ROOT = Path(__file__).resolve().parents[1]
POSITIVE = ("atlas", "external", "replay", "repetition")


def read(path):
    with (ROOT / path).open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def aggregate(rows, counts):
    total = counts[-1]
    statuses = Counter(r["status"] for r in rows)
    assert all(total[k] == statuses[k] for k in (*POSITIVE, "excluded", "finite", "report"))
    assert sum(statuses.values()) == total["rules"] == len({r["rule"] for r in rows}) == 65535
    assert sum(total[k] for k in (*POSITIVE, "report", "finite", "excluded")) == total["rules"]
    excluded = Counter(r["exclusion"] for r in rows if r["status"] == "excluded")
    assert "" not in excluded and sum(excluded.values()) == total["excluded"]
    plates = read("data/highways.csv")
    shapes = read("data/shape-members.csv")
    assert len(plates) == len(shapes) == total["atlas"]
    assert {r["rule"] for r in plates} == {r["rule"] for r in shapes} == {
        r["rule"] for r in rows if r["status"] == "atlas"}
    source = Counter(r["prior_status"] for r in plates)
    unseen = [r for r in plates if r["prior_status"] == "Apparently novel"]
    highways = sum(total[k] for k in POSITIVE)
    last = counts[-2]
    assert last["length"] == 16
    stamp = date.fromisoformat((ROOT / "data/coverage/edition-date.txt").read_text().strip())
    stats = {**{k: v for k, v in total.items() if k != "length"},
             "date": stamp.isoformat(), "highways": highways,
             "decided": highways + total["excluded"], "outside": highways - total["atlas"],
             "drawings": len({s["shape_id"] for s in shapes}),
             "orders": len({s["traversal_id"] for s in shapes}),
             "prior": dict(source), "exclusions": dict(excluded),
             "new_orders": sum(r["traversal_status"] == "Apparently new traversal" for r in unseen),
             "earlier_drawings": sum(r["shape_status"] == "Earlier footprint" for r in unseen),
             "prefix_literals": sum("Prefix theorem" in r["proof"] for r in plates),
             "prefixes": len({r["trace_rule"] for r in plates if "Prefix theorem" in r["proof"]})}
    return stats, {**stats, "last_highways": sum(last[k] for k in POSITIVE),
                   "last_excluded": last["excluded"], "last_finite": last["finite"],
                   "through15": highways - sum(last[k] for k in POSITIVE),
                   "excluded15": total["excluded"] - last["excluded"],
                   "finite15": total["finite"] - last["finite"]}


def block(text, key, body):
    start, stop = f"<!-- {key} -->", f"<!-- /{key} -->"
    if text.count(start) != 1 or text.count(stop) != 1 or text.index(stop) < text.index(start):
        raise ValueError(f"Expected exactly one {key} section")
    return text.split(start)[0] + start + "\n" + body.strip() + "\n" + stop + text.split(stop)[1]


def render(template, values):
    return re.sub(r"{{(\w+)}}", lambda m: format(values[m[1]], ","), template)


def pages(rows, counts, template):
    stats, values = aggregate(rows, counts)
    result = {"data/coverage/summary.json": json.dumps(stats, indent=2, sort_keys=True) + "\n",
              "coverage.html": insert_controls(render(template, values), "back")}
    prior = stats["prior"]
    n = prior["Apparently novel"]
    headline = f"""
As of {stats['date']}, the ledger answers the highway question for **{stats['decided']:,} of {stats['rules']:,}** L-first words of lengths 1–16. Every literal starts at the origin facing north on a blank lattice.

| Outcome | Words | What the evidence establishes |
|---|---:|---|
| Highway | {stats['highways']:,} | The head path eventually repeats with a fixed nonzero displacement. |
| Highway excluded | {stats['excluded']:,} | A translating path is impossible. Other questions about growth can remain open. |
| Finite evidence only | {stats['finite']:,} | The reviewed searches leave the long-term outcome open. |
| Report awaiting proof | {stats['report']:,} | A report alone cannot establish propagation. |

The highway total includes {stats['atlas']:,} illustrated rules, {stats['external']:,} external certificates, {stats['replay']:,} archived replays and {stats['repetition']:,} paths inherited by literal repetition. Each spelling counts once. The illustrated rules trace **{stats['drawings']:,} drawings in {stats['orders']:,} turn orders**. Within this catalogue {stats['prefixes']} proved openings cover {stats['prefix_literals']:,} spellings.

## Prior reports

Historical priority is unassessed for [1,244 sixteen-letter frontier additions](FRONTIER.md) and two twelve-letter searches with [20](data/radeon-twelve/README.md) and [21](data/radeon-ten/README.md) results. The earlier review below covers the other illustrated rules.

**{prior['Previously reported']:,}** rules have an earlier rule-level report and {prior['Previously reported family']} have a published family description. **{prior['Repetition of a reported rule']:,}** repetitions inherit prior reports and {prior['Earlier escape flag']} had an earlier escape flag. Of the [{n} blank starts with no earlier determination in the sources reviewed](catalogue/apparently-novel.md), {stats['earlier_drawings']} have an earlier drawing and {stats['new_orders']} have no earlier matching traversal in those sources. [Review scope](SOURCES.md) · [Drawing comparisons](SHAPES.md)
"""
    result["README.md"] = block((ROOT / "README.md").read_text(), "coverage-summary", headline)
    notes = (ROOT / "coverage-notes.html").read_text()
    notes = block(notes, "edition", f'Updated <time datetime="{stats["date"]}">{stats["date"]}</time>.')
    notes = block(notes, "positive", f"""<p><strong>Highway proofs.</strong> The {stats['highways']:,} positive entries include {stats['atlas']:,} <a href="data/highways.csv">illustrated records</a> with three exact onset clocks. Of the other {stats['outside']:,}, {stats['external']:,} are assigned to external certificates, {stats['replay']:,} to archived replays and {stats['repetition']:,} to repeated spellings. A witness clock suffices to establish a translating tail. Earliest onset requires a separate check of the preceding transient.</p>
<p>The <a href="data/sweep/advance/blank.csv">32-word prefix study</a> includes the <a href="coverage.html#LLRLRRLLLLLLLLLR">period-232 highway</a> and the expanding paths listed below. <a href="data/coverage/summary.json">Download the totals</a>.</p>""")
    items = "".join(f"<li>{num:,} · {escape(name)}</li>" for name, num in sorted(stats["exclusions"].items()))
    notes = block(notes, "exclusions", f'<p><strong>Proved non-highway.</strong> The {stats["excluded"]:,} exclusions divide into these families.</p>\n<ul>{items}</ul>')
    result["coverage-notes.html"] = notes
    for name in ("index.html", "guide.html"):
        page = (ROOT / name).read_text()
        def replace(m):
            return f'<!-- count {m[1]} -->{values[m[1]]:,}<!-- /count -->'
        if name == "index.html":
            page = insert_controls(page)
        result[name] = re.sub(r"<!-- count (\w+) -->.*?<!-- /count -->", replace, page)
    return result
