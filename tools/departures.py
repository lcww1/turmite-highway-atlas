"""Build a single-site inspection panel from each pair of physical traces."""
import json
from pathlib import Path

from verify_shapes import read_rows

DATA = Path(__file__).resolve().parents[1] / "data"


def panel(word, period):
    cert = json.loads((DATA / f"period-{period}/certificate.json").read_text())
    info = cert["rules"][word]
    trace, other = [read_rows(DATA / "traces" / (w + ".csv")) for w in (word, word*2)]
    witness = cert["witness"]
    x, y = witness["site"]
    events = []
    for k, i, turn in witness["copy_phase_turn"]:
        r = trace[i]
        assert (int(r["x"]) + k*info["dx"], int(r["y"]) + k*info["dy"]) == (x, y)
        events.append([k, i, turn, int(r["incoming_heading"]), int(r["read"]), int(other[i]["read"])])
    return f'''<section class="departures" id="departures">
<h2>One cell, {len(events)} departures</h2>
<p>Follow the ant through ({x}, {y}) over three consecutive periods. The eight-letter word and its double turn the same way every time. On visit nine the shorter counter has wrapped to zero while the longer one reads eight.</p>
<div class="depart-inspector" hidden>
<div class="depart-steps"></div>
<div class="depart-view"><svg viewBox="-73 -73 146 146" role="img" aria-label="Incoming and outgoing directions at the selected cell">
<path d="M-61 0H61 M0 -61V61" stroke="#ccd3ca" stroke-width="1.5"/>
<g text-anchor="middle" fill="#536864" font-size="11"><text y="-62">N</text><text x="66" y="4">E</text><text y="70">S</text><text x="-66" y="4">W</text></g>
<g class="arrive" stroke="#23666a" fill="#23666a"><path d="M0 52V0" stroke-width="5"/><circle cy="52" r="4"/></g>
<g class="leave" stroke="#b54623" fill="#b54623"><path d="M0 0V-43" stroke-width="5"/><path d="M0 -54L-7 -41H7Z"/></g>
<circle r="5" fill="#193738"/></svg>
<div aria-live="polite"><strong class="depart-action"></strong><p class="depart-clock"></p>
<p>Read → write</p><div class="depart-values"><a href="../index.html#{word}">{word}</a><b></b>
<a href="../index.html#{word*2}">{word*2}</a><b></b></div></div></div>
</div>
<p>Across a whole period the two traces differ in {cert['read_differences']} of {period} reads. The turns at this cell force the first {len(events)} letters of any repeating instruction sequence that follows this traversal on fresh ground, up to reflection. Through length 16, only <a href="../index.html#{word}">{word}</a> and <a href="../index.html#{word*2}">{word*2}</a> fit. This test concerns the order of moves. Other orders can draw the same edges.</p>
<p><a href="../data/period-{period}/certificate.json">All departures and source records</a> · <a href="../data/traces/{word}.csv">Eight-letter trace</a> · <a href="../data/traces/{word*2}.csv">Doubled trace</a></p>
<script type="application/json" id="depart-data">{json.dumps([info["full_onset"],period,events])}</script>
<script src="../departures.js"></script></section>'''
