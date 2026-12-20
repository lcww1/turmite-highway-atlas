"""Import the December GPU results into the illustrated catalogue, preserving older evidence."""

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
    assert len(words) == len(batch) == 454
    atlas = [r for r in read(DATA / "highways.csv") if r["rule"] not in words]
    members = [r for r in read(DATA / "shape-members.csv") if r["rule"] not in words]
    assert len(members) == len(atlas) == 3994
    old_drawings = {r["shape_id"] for r in members}
    old_turns = {r["traversal_id"] for r in members}
    proof = DATA / "proof-records.json"
    proofs = [r for r in json.loads(proof.read_text()) if r["rule"] not in words]
    for row in batch:
        w = row["rule"]
        a, b, c, p, x, y = (int(row[k]) for k in KEYS)
        sid, tid = row["shape_id"], row["traversal_id"]
        case = f"data/frontier/lean/Cases/{w}.lean"
        page = f"rules/16/{w}.md"
        shape = f"shapes/{sid[:20]}.html#t-{tid[:20]}"
        shape_status = "In earlier index" if sid in old_drawings else "Frontier addition"
        traversal_status = "In earlier index" if tid in old_turns else "Frontier addition"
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
                source_note="The 19 December ledger recorded finite evidence only. Historical priority remains open.",
                geometry_note="The comparison uses the illustrated Shape Index of 19 December 2026.",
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
                edition="2026-12-20",
                source=case,
                source_sha256=hashlib.sha256((ROOT / case).read_bytes()).hexdigest(),
                declaration=f"TurmiteLean.Highways.Frontier.{w}.blank_if_entry",
                condition="The blank orbit satisfies band.Entry at the full onset. Checked numerically.",
            )
        )
        card = ROOT / page
        old = card.read_text() if card.exists() else ""
        body = f"""# {w}

[Open this plate]({WEB}index.html#{w}) · [Drawing and order]({WEB}{shape}) · [Frontier search](../../FRONTIER.md)

![Twelve repeats of {w} and one period](../../images/{w}.png)

| Position onset | Pose onset | Full onset | Least period | Drift (east, north) |
|---:|---:|---:|---:|---:|
| {a:,} | {b:,} | {c:,} | {p:,} | ({x:+d}, {y:+d}) |

The blank lattice starts with the head at the origin facing north. Pose includes the incoming heading. The full event includes the colour read before turning.

**Drawing** · {shape_status} · **Traversal** · {traversal_status}. The comparison uses the 19 December 2026 illustrated index. Historical priority remains open.

## Propagation from the measured entrance

The [Lean case](../../{case}) proves continuation given the entrance at move {c:,}. A [separate forward walk](../../tools/replay_frontier.py) checks that entrance on the blank orbit. The two numerical walks check the clocks and least period.

[Entrance checks](../../data/frontier/entries.csv) · [Axioms](../../data/frontier/lean/axioms.txt) · [Rebuild the proof](../../FRONTIER.md#lean)
"""
        if "<!-- claim-evidence -->" in old:
            body += "\n" + old[old.index("<!-- claim-evidence -->") :]
        card.write_text(body)
    atlas.sort(key=lambda r: (len(r["rule"]), r["rule"]))
    with (DATA / "highways.csv").open("w") as f:
        writer = csv.DictWriter(f, fieldnames=atlas[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(atlas)
    proof.write_text(json.dumps(proofs, indent=2, ensure_ascii=False) + "\n")
    js = DATA / "atlas.js"
    header = js.read_text().splitlines()[0]
    fields = json.loads(header.split(" = ")[1][:-1])
    data = [[int(r[k]) if k in KEYS else r[k] for k in fields] for r in atlas]
    js.write_text(
        header
        + "\nconst atlasRows = "
        + json.dumps(data, ensure_ascii=False, separators=(",", ":"))
        + ";\n"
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
        """<p class="breadcrumb"><a href="index.html?view=frontier#catalogue">Illustrated catalogue</a> · 20 December 2026</p>
<h1>454 highways from the GPU search</h1>
<p>The pilot found 63 highways. The billion-move follow-up found 338 among 17,342 untouched words and 53 among 3,926 Radeon survivors. The remaining 20,877 follow-up words have finite evidence only.</p>
<p>The 454 rules share 231 drawings and 418 turn orders. Compared with the illustrated index on 19 December, they add <strong>133 drawings and 387 orders</strong>. Historical priority remains open.</p>
<p><a href="index.html?view=frontier#catalogue">Browse the plates</a> · <a href="shapes.html?set=frontier#browse">133 added drawings</a> · <a href="data/frontier/records.csv">All clocks and identifiers</a> · <a href="data/frontier/endpoints.csv">Billion-move endpoints</a></p>
<h2>What each check establishes</h2>
<p>The first clock tracks position, the second includes incoming heading and the third includes the colour read. For <a href="index.html#LLRRLRLRRLRLLLLL">LLRRLRLRRLRLLLLL</a>, the colour takes another 4,721 moves to settle after pose. This exceeds four periods.</p>
<p>Two independent numerical walks check the blank start, clocks, least period and translated tape. Lean proves propagation given the measured entrance at the third clock. The transient and earliest clocks are numerical results.</p>
<p><a href="https://github.com/lcww1/turmite-highway-atlas/blob/main/FRONTIER.md">Methods and reproduction</a> · <a href="data/frontier/entries.csv">Entrance checks</a> · <a href="data/frontier/lean/axioms.txt">Lean axioms</a> · <a href="data/frontier/independent.json">Forward checks</a></p>
<h2>Rules by latest full onset</h2>
<p>Choose a rule to inspect its plate. Each trace starts at the first full event of its repeating cycle. Displacements give east and north components.</p>
<div style="overflow-x:auto" role="region" tabindex="0" aria-label="Three clocks and certificates"><table><thead><tr><th>Rule</th><th>Position</th><th>Pose</th><th>Full</th><th>Period</th><th>Shift</th><th>Evidence</th></tr></thead><tbody>"""
    ]
    for r in sorted(batch, key=lambda r: -int(r["full_onset"])):
        w = r["rule"]
        a, b, c, p, x, y = (int(r[k]) for k in KEYS)
        lines.append(
            f'<tr id="{w}"><th scope="row"><a href="index.html#{w}">{w}</a></th>'
            f"<td>{a:,}</td><td>{b:,}</td><td>{c:,}</td><td>{p:,}</td><td>({x:+d}, {y:+d})</td>"
            f'<td><a href="shapes/{r["shape_id"][:20]}.html#t-{r["traversal_id"][:20]}">Order</a> · '
            f'<a href="data/traces/{w}.csv">Trace</a> · <a href="data/frontier/lean/Cases/{w}.lean">Lean</a></td></tr>'
        )
    lines.append("</tbody></table></div>")
    (ROOT / "frontier.html").write_text(document("Frontier highways", "Studies", "\n".join(lines)))


if __name__ == "__main__":
    build()
