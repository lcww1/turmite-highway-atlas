"""Join each expansion to next-length proof-sheet matches."""
from pathlib import Path

from verify_shapes import read_rows

DATA = Path(__file__).resolve().parents[1]/"data"


def expansion(n):
    groups = {r["shape_id"]:[] for r in read_rows(DATA/f"expansion-{n}/members.csv")}
    if n==16:
        return groups
    next_sheet = {13:"fourteen",14:"fifteen",15:"sixteen"}[n]
    for r in read_rows(DATA/next_sheet/"certificates.csv"):
        if r["shape_id"] in groups:
            groups[r["shape_id"]].append(r)
    return groups


def comparison(group, matches):
    # Keep this edition-specific comparison tied to the original volunteer walks.
    original = [r for r in group["rules"] if r["prior_status"] != "Priority unassessed"]
    n = max(len(r["rule"]) for r in original)
    turns = {tid for tid, rows in group["traversals"].items() if any(r in original for r in rows)}
    name,other,edition,count = {
        13: ("thirteen","fourteen","v1.21.0",72),
        14: ("fourteen","fifteen","v1.24.0",111),
        15: ("fifteen","sixteen","v1.27.0",154),
        16: ("sixteen",None,"v1.30.0",224),
    }[n]
    rules = sorted((r for r in original if len(r["rule"])==n), key=lambda r:(int(r["least_period"]), r["rule"]))
    lines = []
    for r in rules:
        w = r["rule"]
        lines.append(f'<tr><td><a href="../index.html#{w}">{w}</a></td>'
                     f'<td>{int(r["least_period"]):,}</td><td>({r["dx"]}, {r["dy"]})</td>'
                     f'<td>{int(r["path_onset"]):,}</td><td>{int(r["full_onset"]):,}</td>'
                     f'<td><a href="../{name}.html#{w}">Onset evidence</a></td></tr>')
    result = [f'<section id="length{n}"><h2>{name.title()}-letter walks</h2>',
              f'<p>These volunteer reports were verified from blank in {edition}. The signed drift of each physical trace is given in east and north coordinates.</p>',
              f'<div class="sr-scroll" tabindex="0" role="region" aria-label="{name.title()}-letter onsets"><table>'
              '<thead><tr><th>Rule</th><th>Period</th><th>Drift</th><th>Path onset</th><th>Full onset</th><th>Replay</th></tr></thead>'
              '<tbody>'+''.join(lines)+'</tbody></table></div>']
    if matches:
        rows = []
        for r in matches:
            w = r["rule"]
            label = "Same order" if r["traversal_id"] in turns else "Different order"
            rows.append(f'<tr><td><a href="../{other}.html#{w}">{w}</a></td>'
                        f'<td>{int(r["period"]):,}</td><td>({r["dx"]}, {r["dy"]})</td>'
                        f'<td>{int(r["path"]):,}</td><td>{label}</td></tr>')
        result.extend([f'<h3>{other.title()}-letter matches</h3>',
            f'<p>These walks on the same edges are in the separate proof sheet. The order comparison uses the {name}-letter walks above. Only the illustrated rules count towards this page’s headline totals.</p>',
            f'<div class="sr-scroll" tabindex="0" role="region" aria-label="{other.title()}-letter matches"><table>'
            '<thead><tr><th>Rule</th><th>Period</th><th>Drift</th><th>Path onset</th><th>Traversal</th></tr></thead>'
            '<tbody>'+''.join(rows)+'</tbody></table></div>'])
    result.append(f'<p><a href="../shapes.html?set={n}#browse">Browse the {count} drawings</a> · '
                  f'<a href="../data/expansion-{n}/members.csv">Membership and witness lines</a> · '
                  f'<a href="../data/expansion-{n}/witnesses.csv">Comparison records</a></p></section>')
    return "\n".join(result)
