"""Import the GPU results into the illustrated catalogue, preserving older evidence."""

from pathlib import Path
import csv
import hashlib
import json
import re
from build_shape_index import document

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
BATCH = DATA / "frontier"
WEB = "https://lcww1.github.io/turmite-highway-atlas/"
METHOD = "Blank replay and conditional Lean propagation"
STATUS = "Priority unassessed"
KEYS = "path_onset pose_onset full_onset least_period dx dy".split()


def read(path):
    with path.open() as stream:
        return list(csv.DictReader(stream))


def build():
    batch = read(BATCH / "records.csv")
    words = {r["rule"] for r in batch}
    assert len(words) == len(batch) == 1244
    ten = {r["rule"] for r in batch if r["cohort"] == "Ten billion"}
    latest = {r["rule"] for r in batch if r["cohort"] == "Hundred billion"}
    assert len(ten) == 384 and len(latest) == 406
    atlas = [r for r in read(DATA / "highways.csv") if r["rule"] not in words]
    members = [r for r in read(DATA / "shape-members.csv") if r["rule"] not in words]
    later = {r["rule"] for r in read(DATA / "late-twelve/records.csv")}
    later.update(r["rule"] for r in read(DATA / "radeon-twelve/records.csv"))
    later.update(r["rule"] for r in read(DATA / "radeon-ten/records.csv"))
    members = [r for r in members if r["rule"] not in later]
    assert len(members) == len(atlas) - len(later) == 3994
    old_drawings = {r["shape_id"] for r in members}
    old_turns = {r["traversal_id"] for r in members}
    prior = read(DATA / "shape-members.csv")
    before_drawings = {r["shape_id"] for r in prior if r["rule"] not in latest}
    before_turns = {r["traversal_id"] for r in prior if r["rule"] not in latest}
    assert (len(before_drawings), len(before_turns)) == (911, 1584)
    proof = DATA / "proof-records.json"
    proofs = [r for r in json.loads(proof.read_text()) if r["rule"] not in words]
    # Preserve proof-record item numbers from the first publication.
    for row in sorted(batch, key=lambda r: (r["rule"] in latest, r["rule"] in ten, r["rule"])):
        w = row["rule"]
        a, b, c, p, x, y = (int(row[k]) for k in KEYS)
        sid, tid = row["shape_id"], row["traversal_id"]
        case = f"data/frontier/lean/Cases/{w}.lean"
        page = f"rules/16/{w}.md"
        shape = f"shapes/{sid[:20]}.html#t-{tid[:20]}"
        campaign_note = ""
        recent = w in latest
        comparison = "pre-release" if recent else "19 December 2026"
        geometry = ("The comparison uses the illustrated index before the 100-billion-move release."
                    if recent else "The comparison uses the illustrated Shape Index of 19 December 2026.")
        if recent:
            campaign_note = (
                "[100-billion-move search](../../data/frontier/hundred-billion.csv) · "
                "[Ten-billion-move endpoint](../../data/frontier/ten-billion.csv) · "
                f"[Rule coverage]({WEB}coverage.html#{w})\n\n"
            )
        elif w in ten:
            campaign_note = (
                "[Ten-billion-move search](../../data/frontier/ten-billion.csv) · "
                "[One-billion-move endpoint](../../data/frontier/endpoints.csv) · "
                f"[Rule coverage]({WEB}coverage.html#{w})\n\n"
            )
        shape_status = "In earlier index" if sid in (before_drawings if recent else old_drawings) else "Frontier addition"
        traversal_status = "In earlier index" if tid in (before_turns if recent else old_turns) else "Frontier addition"
        atlas.append(
            dict(
                rule=w,
                length="16",
                **{k: row[k] for k in KEYS},
                trace_rule=w,
                proof=METHOD,
                prior_status=STATUS,
                source=WEB + "frontier.html#" + w,
                source_label="Frontier search · " + row["cohort"],
                second_source=WEB + case,
                second_label="Lean source",
                source_note="The previous ledger recorded finite evidence only. Historical priority remains open." if recent else "The 19 December ledger recorded finite evidence only. Historical priority remains open.",
                geometry_note=geometry,
                geometry_source="",
                volunteer_number=row["volunteer_number"],
                volunteer_id=row["volunteer_id"],
                image=f"images/{w}.png",
                page=page,
                shape_status=shape_status,
                traversal_status=traversal_status,
            )
        )
        proofs.append(
            dict(
                rule=w,
                kind=METHOD,
                period=p,
                dx=x,
                dy=y,
                certified_from=c,
                trace_sha256=row["trace_sha256"],
                edition="2027-01-01" if recent else "2026-12-21" if w in ten else "2026-12-20",
                source=case,
                source_sha256=hashlib.sha256((ROOT / case).read_bytes()).hexdigest(),
                declaration=f"TurmiteLean.Highways.Frontier.{w}.blank_if_entry",
                condition="The blank orbit satisfies band.Entry at the full onset. Checked numerically.",
            )
        )
        audit = "hundred-billion" if recent else "lean"
        card = ROOT / page
        old = card.read_text() if card.exists() else ""
        body = f"""# {w}

[Open this plate]({WEB}index.html#{w}) · [Drawing and order]({WEB}{shape}) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of {w} and one period](../../images/{w}.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| {a:,} | {b:,} | {c:,} | {p:,} | ({x:+d}, {y:+d}) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · {shape_status} · **Traversal** · {traversal_status}. The comparison uses the {comparison} illustrated index. Historical priority remains open.

{campaign_note}## Propagation from the measured entrance

The [Lean case](../../{case}) proves continuation given the entrance at move {c:,}. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/{audit}/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)
"""
        if "<!-- claim-evidence -->" in old:
            body += "\n" + old[old.index("<!-- claim-evidence -->") :]
        card.write_text(body)
    atlas.sort(key=lambda r: (len(r["rule"]), r["rule"]))
    with (DATA / "highways.csv").open("w") as f:
        writer = csv.DictWriter(f, fieldnames=atlas[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(atlas)
    proofs.sort(key=lambda r: (r["rule"] in latest, r["rule"] in later))
    proof.write_text(json.dumps(proofs, indent=2, ensure_ascii=False) + "\n")
    js = DATA / "atlas.js"
    header = js.read_text().splitlines()[0]
    fields = json.loads(header.split(" = ")[1][:-1])
    data = [[int(r[k]) if k in KEYS else r[k] for k in fields] for r in atlas]
    js.write_text(
        header
        + "\nconst atlasRows = "
        + json.dumps(data, ensure_ascii=False, separators=(",", ":"))
        + ";\nconst tenBillionRules = new Set("
        + json.dumps(sorted(ten), separators=(",", ":"))
        + ");\nconst hundredBillionRules = new Set("
        + json.dumps(sorted(latest), separators=(",", ":"))
        + ");\n"
    )
    catalogue([r for r in atlas if len(r["rule"]) == 16])
    study(batch)


def catalogue(rows):
    links = []
    for n, i in enumerate(range(0, len(rows), 128), 1):
        path = ROOT / f"catalogue/length-16-{n}.md"
        links.append(f"[Part {n}]({path.name})")
        lines = [
            f"# 16-letter rules · part {n}",
            "",
            "[All lengths](README.md)",
            "",
            "| Rule | Path onset | Pose onset | Full onset | Period | Drift (E, N) | Rule determination | Drawing | Traversal |",
            "|---|---:|---:|---:|---:|---:|---|---|---|",
        ]
        for r in rows[i : i + 128]:
            a, b, c, p, x, y = (int(r[k]) for k in KEYS)
            lines.append(
                f"| [{r['rule']}](../{r['page']}) | {a:,} | {b:,} | {c:,} | {p:,} | ({x:+d}, {y:+d}) | "
                f"{r['prior_status']} | {r['shape_status']} | {r['traversal_status']} |"
            )
        path.write_text("\n".join(lines) + "\n")
    index = ROOT / "catalogue/README.md"
    index.write_text(
        re.sub(
            r"(?m)^\| 16 \| .*", f"| 16 | {len(rows):,} | " + " · ".join(links) + " |", index.read_text()
        )
    )


def study(batch):
    lines = [
        """<p class="breadcrumb"><a href="index.html?view=frontier#catalogue">Illustrated catalogue</a> · 1 January 2027</p>
<h1>1,244 highways from the GPU search</h1>
<p>The M5 Pro found <strong>406 more highways</strong> among the 20,493 rules carried forward to 100 billion moves. They give 213 drawings and 379 traversal orders. The illustrated index gains <strong>118 drawings and 349 orders</strong>. All 406 have a numerical blank entrance and a conditional Lean proof.</p>
<p class="index-links"><a href="index.html?view=hundred-billion#catalogue">Browse the 406 plates</a> · <a href="shapes.html?set=hundred-billion#browse">118 added drawings</a> · <a href="data/frontier/hundred-billion.csv">All 20,493 outcomes</a> · <a href="data/frontier/hundred-billion/signoff.json">Lean sign-off</a> · <a href="#clocks">Three-clock table</a></p>
<p>The last ten billion moves alone contributed 20 highways and seven new drawings. Across the whole search, recorded moves per new drawing rose roughly tenfold from the previous campaign. <a href="https://github.com/lcww1/turmite-highway-atlas/blob/main/FRONTIER.md#what-the-extra-moves-bought">Compare the returns and the cost</a>.</p>
<p>At move 99,197,628,566, <a href="index.html#LLRLRLRRLLRLLRLL">LLRLRLRRLLRLLRLL</a> reached the latest full onset in this search. The longest period in the batch is 40,596 moves for <a href="index.html#LRLLLRLLRLLRRRRL">LRLLLRLLRLLRRRRL</a>.</p>
<p>Of the 20,087 finite results, 91 have separate exclusion proofs. The <a href="coverage.html">coverage ledger</a> leaves 19,996 of these rules open. A finite run alone cannot rule out a later highway.</p>
<details id="returns"><summary>What the extra moves bought</summary>
<p>Of the 406 rules, <strong>123</strong> trace drawings absent from the earlier index, <strong>236</strong> traverse known drawings in a new order and <strong>47</strong> reach an order already on file. The 118 added drawings include 114 represented by just one new rule.</p>
<p>Stopping at 50 billion moves would have missed 147 highways and 39 drawings. The cost per added drawing rose from 1.66 trillion to 17.20 trillion recorded moves. This comparison counts each final endpoint once. It omits repeated work and gives no estimate of electricity use.</p>
<p>Of 259.1 elapsed hours, 46.5 followed the end of GPU screening. Sparse CPU replay supplied 115 highways, including 45 drawings found only that way. It also exposed an opportunity to save work. The last 212 recoveries produced 206 signals, all ruled out by a colour mismatch ahead of the ant. A finite mismatch rules out that continuation alone.</p>
<p><a href="data/frontier/hundred-billion/screen.csv">GPU stops</a> · <a href="data/frontier/hundred-billion/signals.csv">1,203 probes</a> · <a href="data/frontier/hundred-billion/recoveries.csv">Last 212 recoveries</a> · <a href="data/frontier/hundred-billion/run.json">Timing and restart record</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/main/FRONTIER.md#where-to-spend-the-next-search-budget">Next experiments</a></p>
</details>
<h2>Earlier searches</h2>
<p>The ten-billion-move search found <strong>384 more highways</strong> among 20,877 words that were still open after one billion moves. Their paths give 235 drawings and 357 traversal orders. Compared with the 20 December index, <strong>124 drawings and 329 orders</strong> are additions. The other 20,493 words reached ten billion moves. Later <a href="coverage-notes.html#paired-crossings">logarithmic growth proofs</a> exclude highways for 17 of them. A <a href="coverage-notes.html#four-edges">four-sided expansion proof</a> with a compiled entrance resolves one more. <a href="coverage-notes.html#face-parity">Starting-room recurrence</a> resolves eight others. <a href="coverage-notes.html#homing">Josh Miller’s homing theorem</a> resolves 47 more. The <a href="coverage-notes.html#homing-equality">extension to θ = 1</a> excludes another 18, leaving 20,402 open before the latest release.</p>
<p class="index-links"><a href="index.html?view=ten-billion#catalogue">Browse the 384 plates</a> · <a href="shapes.html?set=ten-billion#browse">124 added drawings</a> · <a href="data/frontier/ten-billion.csv">Ten-billion-move results</a></p>
<p>The pilot found 63 highways. Its billion-move follow-up found 338 among 17,342 untouched words and 53 among 3,926 Radeon survivors. Together the December searches give 399 drawings and 752 turn orders. By 21 December the illustrated index had gained 257 drawings and 716 orders. Historical priority remains open.</p>
<p><a href="index.html?view=frontier#catalogue">All 1,244 plates</a> · <a href="shapes.html?set=frontier#browse">375 added drawings</a> · <a href="data/frontier/records.csv">Clocks and identifiers</a> · <a href="data/frontier/endpoints.csv">Billion-move endpoints</a></p>
<h2>What each check establishes</h2>
<p>The first clock tracks position, the second includes incoming heading and the third includes the colour read. For <a href="index.html#LLRRLRLRRLRLLLLL">LLRRLRLRRLRLLLLL</a>, the colour takes another 4,721 moves to settle after pose. This exceeds four periods. In the ten-billion-move batch, <a href="index.html#LLRLRLLLLLRRRLLR">LLRLRLLLLLRRRLLR</a> takes another 13,203 moves, more than five periods of 2,428.</p>
<p>Two independent numerical walks check the blank start, clocks, least period and translated tape. Lean proves propagation given the measured entrance at the third clock. The transient and earliest clocks are numerical results.</p>
<p><a href="https://github.com/lcww1/turmite-highway-atlas/blob/main/FRONTIER.md">Methods and reproduction</a> · <a href="data/frontier/entries.csv">Entrance checks</a> · <a href="data/frontier/hundred-billion/axioms.txt">406-case axiom report</a> · <a href="data/frontier/lean/axioms.txt">Earlier axiom report</a> · <a href="data/frontier/independent.json">Forward checks</a></p>
<h2 id="clocks">Rules by latest full onset</h2>
<p>The first 406 rows come from the 100-billion-move search, followed by the 384 ten-billion-move results. Choose a rule to inspect its plate. Each trace starts at the first full event of its repeating cycle. Displacements give east and north components.</p>
<div style="overflow-x:auto" role="region" tabindex="0" aria-label="Three clocks and certificates"><table><thead><tr><th>Rule</th><th>Position</th><th>Pose</th><th>Full</th><th>Period</th><th>Shift</th><th>Evidence</th></tr></thead><tbody>"""
    ]
    for r in sorted(batch, key=lambda r: -int(r["full_onset"])):
        w = r["rule"]
        a, b, c, p, x, y = (int(r[k]) for k in KEYS)
        lines.append(
            f'<tr id="{w}" data-cohort="{r["cohort"]}"><th scope="row"><a href="index.html#{w}">{w}</a></th>'
            f"<td>{a:,}</td><td>{b:,}</td><td>{c:,}</td><td>{p:,}</td><td>({x:+d}, {y:+d})</td>"
            f'<td><a href="shapes/{r["shape_id"][:20]}.html#t-{r["traversal_id"][:20]}">Order</a> · '
            f'<a href="data/traces/{w}.csv">Trace</a> · <a href="data/frontier/lean/Cases/{w}.lean">Lean</a></td></tr>'
        )
    lines.append("</tbody></table></div>")
    (ROOT / "frontier.html").write_text(document("Frontier highways", "Studies", "\n".join(lines)))


if __name__ == "__main__":
    build()
