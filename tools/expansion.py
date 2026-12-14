"""Join the 72 drawings from length thirteen to their matching proof-sheet entries."""
from pathlib import Path

from verify_shapes import read_rows

DATA = Path(__file__).resolve().parents[1]/"data"


def expansion():
    groups = {r["shape_id"]:[] for r in read_rows(DATA/"expansion-13/members.csv")}
    for r in read_rows(DATA/"fourteen/certificates.csv"):
        if r["shape_id"] in groups:
            groups[r["shape_id"]].append(r)
    return groups


def comparison(group, matches):
    rules = sorted(group["rules"], key=lambda r:(int(r["least_period"]), r["rule"]))
    lines = []
    for r in rules:
        w = r["rule"]
        lines.append(f'<tr><td><a href="../index.html#{w}">{w}</a></td>'
                     f'<td>{int(r["least_period"]):,}</td><td>({r["dx"]}, {r["dy"]})</td>'
                     f'<td>{int(r["path_onset"]):,}</td><td>{int(r["full_onset"]):,}</td>'
                     f'<td><a href="../thirteen.html#{w}">Onset evidence</a></td></tr>')
    result = ['<section id="length13"><h2>Thirteen-letter walks</h2>',
              '<p>These volunteer reports were verified from blank in v1.21.0. The signed drift of each physical trace is given in east and north coordinates.</p>',
              '<div class="sr-scroll" tabindex="0" role="region" aria-label="Thirteen-letter onsets"><table>'
              '<thead><tr><th>Rule</th><th>Period</th><th>Drift</th><th>Path onset</th><th>Full onset</th><th>Replay</th></tr></thead>'
              '<tbody>'+''.join(lines)+'</tbody></table></div>']
    if matches:
        rows = []
        for r in matches:
            w = r["rule"]
            label = "Same order" if r["traversal_id"] in group["traversals"] else "Different order"
            rows.append(f'<tr><td><a href="../fourteen.html#{w}">{w}</a></td>'
                        f'<td>{int(r["period"]):,}</td><td>({r["dx"]}, {r["dy"]})</td>'
                        f'<td>{int(r["path"]):,}</td><td>{label}</td></tr>')
        result.extend(['<h3>Fourteen-letter matches</h3>',
            '<p>These walks on the same edges are in the separate proof sheet. The order comparison uses the thirteen-letter walks above. Only the illustrated rules count towards this page’s headline totals.</p>',
            '<div class="sr-scroll" tabindex="0" role="region" aria-label="Fourteen-letter matches"><table>'
            '<thead><tr><th>Rule</th><th>Period</th><th>Drift</th><th>Path onset</th><th>Traversal</th></tr></thead>'
            '<tbody>'+''.join(rows)+'</tbody></table></div>'])
    result.append('<p><a href="../shapes.html?set=13#browse">Browse the 72 drawings</a> · '
                  '<a href="../data/expansion-13/members.csv">Membership and witness lines</a> · '
                  '<a href="../data/expansion-13/witnesses.csv">Comparison records</a></p></section>')
    return "\n".join(result)
