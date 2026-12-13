"""Verify late nine-letter reports, the independent onset windows and their sources."""
import argparse
from pathlib import Path
import tempfile

from build_shape_index import document
from shape_geometry import MIRROR
from verify import records
from verify_extensions import ROOT, record, window, replay, compile_walkers, sha256

DATA = ROOT/"data/nine"
INFO = DATA/"certificates.csv"


def cases(info=INFO):
    for row in records(info):
        for k in ("period","dx","dy","path","pose","full","certified_from","edges_per_repeat"):
            row[k] = int(row[k])
        yield row


def preview(trace, a):
    # Show one complete physical period, with an open start and filled endpoint.
    points = [(x,-y) for x,y,_,_ in trace]
    points.append((points[0][0]+a["dx"],points[0][1]-a["dy"]))
    x,y = zip(*points)
    box = f"{min(x)-1} {min(y)-1} {max(x)-min(x)+2} {max(y)-min(y)+2}"
    coords = " ".join(f"{u},{v}" for u,v in points)
    return f"""<svg viewBox="{box}" role="img" width="100%" height="192" aria-label="{a['rule']} from full onset, north up">
<polyline points="{coords}" stroke="#27676d" stroke-width=".14" fill="none" stroke-linejoin="round"/>
<circle cx="{x[0]}" cy="{y[0]}" r=".26" fill="#fcfbf7" stroke="#172c2e" stroke-width=".1"/>
<circle cx="{x[-1]}" cy="{y[-1]}" r=".25" fill="#bd4826"/></svg>"""


def check_reports(tmp, entries, all_rows, sheet, length, details=None):
    items, rows = [], []
    data = ROOT/"data"/sheet
    for i,a in enumerate(entries,2):
        w = a["rule"]
        d = data/w
        assert len(w)==length
        line, = [r for r in all_rows if r["rule"]==w]
        assert line["status"] in ("atlas","replay") and line["replay_ref"] == f"{sheet}/certificates.csv:{i}"
        source, = records(d/"recheck.csv")
        assert source["rule"] == w.translate(MIRROR) and source["stop"]=="escaped"
        assert a["source"].endswith("/"+source["rule"]+".csv#L2")
        assert int(source["onset"]) == a["path"]
        assert int(source["period"]) == int(source["tail_period"]) == a["period"]
        assert (-int(source["dx"]),-int(source["dy"])) == (a["dx"],a["dy"])
        assert a["certified_from"] == a["path"]+4*a["period"]
        for key in ("trace","window"):
            assert sha256((d/(key+".csv")).read_bytes()).hexdigest() == a[key+"_sha256"]
        trace,_ = record(a,d/"trace.csv")
        window(a,d,trace)
        if tmp:
            replay(a,d,tmp)
        path = f"data/{sheet}/{w}"
        rows.append(f'<tr><td><a href="#{w}">{w}</a></td><td>{a["period"]}</td>'
                    f'<td>({a["dx"]:+d}, {a["dy"]:+d})</td><td>{a["path"]:,}</td><td>{a["pose"]:,}</td>'
                    f'<td>{a["full"]:,}</td><td>{a["full"]-a["path"]:,}</td></tr>')
        extra = details(a) if details else ""
        items.append(f"""<article id="{w}"><h2>{w} · {a['period']} moves</h2>
{preview(trace,a)}
<p>Path from {a['path']:,} · full event from {a['full']:,}</p>
<p><a href="{path}/trace.csv">Trace</a> · <a href="{path}/window.csv">Onset window</a> · <a href="coverage.html#{w}">Coverage</a></p>
<p><a href="{a['source']}">McNamara’s report for {source['rule']}</a> · <a href="{path}/recheck.csv">Offline row</a></p>{extra}</article>""")
    return items, rows


def verify(tmp):
    entries = list(cases())
    assert [a["period"] for a in entries] == [212,232,260,280,308,324,484]
    assert len({r["rule"] for r in entries}) == 7
    all_rows = [r for r in records(ROOT/"data/coverage/rules.csv") if r["length"] == "9"]
    assert len(all_rows)==256 and sum(r["status"]=="excluded" for r in all_rows)==12
    assert sum(r["status"]=="finite" for r in all_rows)==197
    assert sum(r["status"] in ("atlas","external","replay","repetition") for r in all_rows)==47
    items, rows = check_reports(tmp, entries, all_rows, "nine", 9)
    body = f"""<p class="breadcrumb"><a href="coverage.html">Rule coverage</a> · Length 9</p>
<h1>Seven late highways</h1>
<p>All 47 reported nine-letter highways in the survey now have propagation proofs. Of the 256 rules, 12 have proofs excluding a highway and 197 remain unresolved. These seven were the last reports awaiting proof. Every one starts repeating after more than a billion moves.</p>
<p>Tim McNamara reported the mirrored rules and path onsets. We replayed each literal word from blank, proved perpetual translation and checked the least period. The path onset agrees in all seven cases. A second program checked the onset clocks and all 2,100 departures.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Onsets in completed moves"><table><thead><tr><th>Rule</th><th>Period</th><th>Drift</th><th>Path</th><th>Heading too</th><th>Full event</th><th>Full − path</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table></div>
<p>For four rules, the heading and colour settle one move after the path. For <a href="#LLLLRLRRL">LLLLRLRRL</a> the colour takes 225 moves. At that point the path has already been repeating for nearly half a period.</p>
<p>Each diagram shows a single period from the first repeating full event, north up. The open circle marks the start and the orange dot marks the end. The source rows establish an earlier report of each rule. They do not contain the ordered turns. We make no claim of a new shape or traversal.</p>
<div class="drawing-grid">{''.join(items)}</div>
<p><a href="data/nine/certificates.csv">All certificates and digests</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.13.0/METHODS.md#nine-letter-reports">Reproduction</a></p>"""
    return document("Seven late highways", '<a href="coverage.html">Coverage</a><a href="shapes.html">Shapes</a>', body)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank", action="store_true", help="Rerun both blank walks, over 320 billion moves in total")
    parser.add_argument("--write", action="store_true", help="Regenerate nine.html")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp) if args.blank else None
        if tmp:
            compile_walkers(tmp)
        page = verify(tmp)
        if args.write:
            (ROOT/"nine.html").write_text(page)
        assert (ROOT/"nine.html").read_text() == page
    print("Seven prior reports, seven onset windows and 2,100 physical departures checked.")
