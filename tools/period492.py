"""Build the period-492 study with the rule files and turns embedded for offline use."""
from pathlib import Path
import csv,json
from itertools import product
from verify_exceptions import exceptional

BASE="data/family-24/period-492"
ROOT=Path(__file__).resolve().parents[1]


def rows(name):
    with (ROOT/BASE/name).open() as f:
        return list(csv.DictReader(f))


def stem(r):
    return f"Small{r['length']}x{r['path']}"


def pair(n,i):
    a,b,c=list(product(range(n-4),range(n-3),range(n-1)))[i]
    return (a,b,c),(n-5-a,n-4-b,n-2-c)


def evidence(group):
    tr=[]
    for r in group:
        path=BASE+"/"+stem(r)
        clocks=''.join(f"<td>{int(r[k]):,}</td>" for k in ("path","pose","full","time"))
        tr.append(f"""<tr><th scope="row"><a href="{path}/plate.png">{r['length']}</a></th><td><code>{r['rule']}</code></td>{clocks}
<td><a href="{path}.lean">Proof</a> · <a href="{path}.txt">Audit</a> · <a href="{path}/trace.csv">Trace</a> · <a href="{path}/window.csv">Window</a></td></tr>""")
    return f"""<div class="sr-scroll" tabindex="0" role="region" aria-label="Rules and onset clocks">
<table><thead><tr><th>Letters</th><th>Word</th><th>Path</th><th>Pose</th><th>Full read</th><th>Proved from</th><th>Files</th></tr></thead>
<tbody>{''.join(tr)}</tbody></table></div>"""


def records(n):
    rs=rows(f"fixed{n}.csv")
    return f"""<details><summary>Period {80*n-68} · {len(rs)} orders at {rs[0]['length']} letters</summary>
<p><a href="{BASE}/Orders{n}.lean">All orders at this length</a> · <a href="{BASE}/fixed{n}.csv">Exact words and splits</a></p>
{evidence(rs)}</details>"""


def study():
    fixed=rows("fixed7.csv")
    caps=rows("bounds.csv")
    allseven=rows("roster7.csv")
    first=rows("first36.csv")
    mx=max(int(r["B"]) for r in caps)
    buttons=[]
    details=[]
    summary=[]
    data=[]
    for i,(r,cap) in enumerate(zip(fixed,caps,strict=True)):
        d,e=pair(7,i)
        t=exceptional(7,d)
        group=sorted([q for q in allseven if int(q['order'])==i],
                     key=lambda q:(q['rule']!=r['rule'],int(q['length']),int(q['path'])))
        assert r['rule']==group[0]['rule']
        g=[{k:q[k] for k in ('rule','a','b','c','dx','dy','path','pose','full','time')} for q in group]
        data.append(dict(turns=t+exceptional(7,e),first=len(t),d=d,e=e,lower=cap['B'],cases=g,
                         carry=cap['rule'],entry=cap['time'],length=mx,clock=first[i]['time']))
        buttons.append(f'<button type="button" data-order="{i}" aria-label="Select {d}" aria-pressed="false">{" ".join(map(str,d))}</button>')
        path=BASE+"/"+stem(r)
        summary.append(f"""<tr data-line="{i}"><th scope="row"><a href="#pick-{i}">{d}</a></th>
<td>{e}</td><td>{len(t)} + {492-len(t)}</td><td><a href="{path}/plate.png">{int(r['path']):,}</a></td>
<td><a href="{path}.lean">{int(r['time']):,}</a></td><td><a href="{BASE}/Bound{i:02}.lean">{cap['B']}</a></td></tr>""")
        details.append(f'<details id="pick-{i}"><summary>{d} and {e} · {len(group)} verified {"rules" if len(group)>1 else "rule"}</summary>{evidence(group)}</details>')
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">24 edges</a> · <a href="period412.html">Period 412</a></p>
<h1>All 36 period-492 orders</h1>
<p>Choose a first block. Every order has a 64-letter rule that starts on a blank grid. Each also occurs at every primitive length from <strong>{mx}</strong> onwards. The reference length is seven.</p>
<p><a href="#table492">All 36 pairs</a> · <a href="#shorter492">Shorter rules</a> · <a href="#files492">Plates and proofs</a> · <a href="{BASE}/Orders7.lean">Lean theorem</a> · <a href="PERIOD492.md">Report and reproduction</a></p>
<section class="sr-console" id="lab492" hidden>
<div class="six-layout">
<div><h2>First block counts</h2>
<div class="six-choices" aria-label="Choose a, b and c">{''.join(buttons)}</div>
<h3 id="pair492"></h3>
<p id="numbers492"></p>
<label for="carrier492">Rule length and path onset</label><select id="carrier492"></select>
<code id="word492"></code>
<div class="six-links"><a id="save492" download>Download word</a> · <a id="build492">Inspect the entrance</a></div>
</div>
<div><svg id="walk492" viewBox="0 0 432 350" role="img" aria-label="Traversal in the east-facing frame"></svg>
<div class="six-status"><strong id="tick492"></strong><span id="head492"></span></div>
<input type="range" id="phase492" min="0" max="492" value="206" aria-label="Completed moves">
<div class="sr-lengths" id="steps492"><button data-go="0">Start</button><button data-go="back" aria-label="Previous move">−1</button><button data-go="boundary">Block 2</button><button data-go="next" aria-label="Next move">+1</button><button data-go="492">End</button></div>
<p class="six-caption">Teal shows block one and orange block two. The arrow starts facing east. Change order without moving the slider to compare positions.</p></div></div>
<div id="facts492" class="six-facts"></div><p id="source492"></p><div class="six-links" id="links492"></div>
</section>
<section class="sr-console" id="carry492" hidden>
<h2>Choose the extra turns</h2>
<p id="prefix492"></p>
<label for="tail492">Free letters · enter any sequence of L and R</label>
<input id="tail492" type="text" value="LRRLLRLR" maxlength="2048" spellcheck="false" autocapitalize="characters">
<p id="report492" role="status"></p>
<code id="encoded492"></code>
<div class="six-links"><a id="download492" download>Download this rule</a> · <a href="{BASE}/AllTails.lean">Proof for all 36 orders</a> · <a href="{BASE}/Diversity.lean">General theorem</a></div>
</section>
<script type="application/json" id="data492">{json.dumps(data,separators=(',',':'))}</script>
<script defer src="period492.js"></script>
<h2 id="table492">One common length</h2>
<p>Each row gives one proved 64-letter rule. The two blocks exchange under a change of phase. The path clock links to a plate. The proof clock links to the Lean certificate. The last column gives the sufficient length for a separate construction.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Period-492 orders">
<table><thead><tr><th>First block</th><th>Second block</th><th>Moves</th><th>Path onset</th><th>Proved from</th><th>All lengths from</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
<h2>Three cells to read the order</h2>
<p>At a valid entrance the prior departures at (−4, −3), (−2, −5) and (3, −3) are 22 − <i>a</i>, 23 − <i>b</i> and 5 − <i>c</i>. The search also checks the entire history along the thirteen forward rays. The last order found was <a href="#pick-32">(1, 1, 2) with (1, 2, 3)</a>.</p>
<h2>How soon could the entrance occur?</h2>
<p>Through move 3,100, the search tried every choice at each new read rank. Across 154,502 terminal prefixes, none reached this entrance. This covers every compatible rule length. The path can start repeating before the full entrance history is present. <a href="{BASE}/ClockBound.lean">Lean bound on the reads</a> · <a href="{BASE}/early.csv">Independent search counts</a></p>
<h2 id="shorter492">How short can the rule be?</h2>
<p>The shortest common length lies between 29 and 43 for period 332, between 37 and 54 for period 412, and between 45 and 64 for period 492. The lower bounds count how many distinct words fit the forced opening. Each group includes a direct witness for every order. A particular approach can force its spelling even when another approach gives a shorter rule. <a href="{BASE}/Itinerary.lean">The exact turn test</a> · <a href="{BASE}/itinerary.py">Path compiler</a></p>
<div class="six-groups">{records(5)}{records(6)}</div>
<h2 id="files492">Plates and certificates</h2>
<p>The {len(allseven)} rules below cover the first verified set, the common length and the sources for longer constructions. Select a word length to open the plate. The onset clocks are computed independently. Lean verifies the path from blank to the proof clock and the infinite continuation.</p>
<p><a href="{BASE}/roster7.csv">All records at seven</a> · <a href="{BASE}/fixed7.csv">The 64-letter set</a> · <a href="{BASE}/bounds.csv">Prefix lengths</a> · <a href="{BASE}/kernel.txt">Kernel replay</a></p>
<div class="six-groups">{''.join(details)}</div>"""
