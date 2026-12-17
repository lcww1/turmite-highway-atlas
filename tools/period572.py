"""Build the period-572 study with the rule files and turns embedded for offline use."""
from pathlib import Path
import csv,json
from itertools import product
from verify_exceptions import exceptional

BASE="data/family-24/period-572"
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


def shorter():
    return f"""<p>At period 412, all 15 orders now occur at 53 letters. The last pair was (0, 2, 1) and (1, 0, 3). <a href="period412.html">See the original comparison</a>.</p>
<div class="six-groups">{records(6)}</div>"""


def study():
    fixed=rows("fixed8.csv")
    label=" or ".join(map(str,sorted({int(q["length"])for q in fixed})))
    caps=rows("bounds.csv")
    allrules=rows("roster8.csv")
    import sys
    sys.path.insert(0,str(ROOT/BASE))
    import approach
    by={}
    for entry in rows("gates.csv"):
        by.setdefault(entry["rule"],[]).append(entry)
    cells={r["x"]+","+r["y"]:r["variable"] for r in rows("field.csv") if r["variable"]}
    def stage(d):
        start,turns=approach.last(8,d)
        field={f"{x},{y}":v for (x,y),v in approach.earlier(8,d).items()}
        return dict(start=start,turns=turns,fields=field)
    mx=max(int(r["B"]) for r in caps)
    buttons=['<b>a, b</b>']+[f"<b>{v}</b>" for v in range(7)]
    details=[]
    summary=[]
    data=[]
    for i,(r,cap) in enumerate(zip(fixed,caps,strict=True)):
        d,e=pair(8,i)
        t=exceptional(8,d)
        group=sorted([q for q in allrules if int(q['order'])==i],
                     key=lambda q:(q['rule']!=r['rule'],int(q['length']),int(q['path'])))
        assert r['rule']==group[0]['rule']
        g=[{k:q[k] for k in ('rule','a','b','c','dx','dy','path','pose','full','time')} for q in group]
        for q in g:q["gates"]=by[q["rule"]]
        data.append(dict(gates=[stage(d),stage(e)],cells=cells,turns=t+exceptional(8,e),first=len(t),d=d,e=e,lower=cap['B'],cases=g,
                         carry=cap['rule'],entry=cap['time'],length=mx))
        cut=' class="second"' if i//7==5 else ''
        if i%7==0:buttons.append(f'<b{cut}>{d[0]}, {d[1]}</b>')
        buttons.append(f'<button type="button"{cut} data-order="{i}" aria-label="Select {d}" title="{d}" aria-pressed="false">{d[2]}</button>')
        path=BASE+"/"+stem(r)
        summary.append(f"""<tr data-line="{i}"><th scope="row"><a href="#pick-{i}">{d}</a></th>
<td>{e}</td><td>{len(t)} + {572-len(t)}</td><td><a href="{path}/plate.png">{int(r['path']):,}</a></td>
<td><a href="{path}.lean">{int(r['time']):,}</a></td><td><a href="{BASE}/Bound{i:02}.lean">{cap['B']}</a></td></tr>""")
        details.append(f'<details id="pick-{i}"><summary>{d} and {e} · {len(group)} verified {"rules" if len(group)>1 else "rule"}</summary>{evidence(group)}</details>')
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">24 edges</a> · <a href="period492.html">Period 492</a></p>
<h1>All 70 period-572 orders</h1>
<p>Choose a first block. Every order has a rule of {label} letters that starts on a blank grid. Each also occurs at every primitive length from <strong>{mx}</strong> onwards. The reference length is eight.</p>
<p><a href="#approach572">Final approach</a> · <a href="#table572">All 70 pairs</a> · <a href="#shorter572">Shorter rules</a> · <a href="#files572">Plates and proofs</a> · <a href="{BASE}/Orders8.lean">Lean theorem</a> · <a href="PERIOD572.md">Report and reproduction</a></p>
<section class="sr-console" id="lab572" hidden>
<div class="six-layout">
<div><h2>Choose the first block</h2>
<p>Pick a row for <i>a, b</i> and a column for <i>c</i>.</p>
<div class="six-choices" aria-label="Choose a, b and c">{''.join(buttons)}</div>
<h3 id="pair572"></h3>
<p id="numbers572"></p>
<label for="carrier572">Rule length and path onset</label><select id="carrier572"></select>
<code id="word572"></code>
<div class="six-links"><a id="save572" download>Download word</a> · <a id="build572">Inspect the entrance</a></div>
</div>
<div><svg id="walk572" viewBox="0 0 432 350" role="img" aria-label="Traversal in the east-facing frame"></svg>
<div class="six-status"><strong id="tick572"></strong><span id="head572"></span></div>
<input type="range" id="phase572" min="0" max="572" value="254" aria-label="Completed moves">
<div class="sr-lengths" id="steps572"><button data-go="0">Start</button><button data-go="back" aria-label="Previous move">−1</button><button data-go="boundary">Block 2</button><button data-go="next" aria-label="Next move">+1</button><button data-go="572">End</button></div>
<p class="six-caption">Teal shows block one and orange block two. The arrow starts facing east. Change order without moving the slider to compare positions.</p></div></div>
<div id="facts572" class="six-facts"></div><p id="source572"></p><div class="six-links" id="links572"></div>
</section>
<section id="approach572" hidden class="sr-console">
<div class="six-layout">
<div>
<h2 id="gate-title572"></h2>
<p>Switch between the two phases of this order. The numbers count earlier departures, before taking any remainder. A triangle marks the heading.</p>
<div class="sr-lengths" id="gates572" aria-label="Select the entrance phase"><button></button><button></button></div>
<p id="gate-info572"></p>
<p id="deduct572"></p>
<p>Each parameter subtracts its value from all four sites of the matching square. This is the complete dependence on the split at the entrance. At the earlier start of a 75-move approach, the same three squares determine the history.</p>
<p id="mass572"></p>
</div>
<div>
<svg id="board572" viewBox="0 0 378 298" role="img" aria-label="Departure counts during the final approach"></svg>
<div class="six-status"><strong id="gate-count572"></strong><span id="gate-head572"></span></div>
<input type="range" id="gate-phase572" min="0" max="75" value="0" aria-label="Approach moves">
<div class="sr-lengths" id="gate-steps572"><button data-move="start">Start</button><button data-move="-1" aria-label="Previous approach move">−1</button><button data-move="1" aria-label="Next approach move">+1</button><button data-move="finish">Entrance</button></div>
<p id="gate-clock572"></p>
</div></div>
<p>The diagram shows the part of the protected rays where a nonzero count can occur. Sites farther ahead must be untouched. <a href="{BASE}/gates.csv">Both phases for each rule</a> · <a href="{BASE}/field.csv">All cell formulas</a> · <a href="{BASE}/Stencil.lean">Lean theorem</a></p>
</section>
<section class="sr-console" id="carry572" hidden>
<h2>Choose the extra turns</h2>
<p id="prefix572"></p>
<label for="tail572">Free letters · enter any sequence of L and R</label>
<input id="tail572" type="text" value="LRRLLRLR" maxlength="2048" spellcheck="false" autocapitalize="characters">
<p id="report572" role="status"></p>
<code id="encoded572"></code>
<div class="six-links"><a id="download572" download>Download this rule</a> · <a href="{BASE}/AllTails.lean">Proof for all 70 orders</a> · <a href="data/family-24/period-492/Diversity.lean">General theorem</a></div>
</section>
<script type="application/json" id="data572">{json.dumps(data,separators=(',',':'))}</script>
<script defer src="period572.js"></script>
<h2 id="table572">A rule for each order</h2>
<p>Each row gives one proved rule. The two blocks exchange under a change of phase. The path clock links to a plate. The proof clock links to the Lean certificate. The last column gives the sufficient length for a separate construction.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Period-572 orders">
<table><thead><tr><th>First block</th><th>Second block</th><th>Moves</th><th>Path onset</th><th>Proved from</th><th>All lengths from</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
<h2>Three cells distinguish 140 starting phases</h2>
<p>At a valid entrance, read the earlier departures at (−4, −3), (−2, −5) and (3, −3). Subtract them from 26, 27 and 6 to recover <i>a</i>, <i>b</i> and <i>c</i>. The entire history on the thirteen forward rays must also agree.</p>
<p>For every reference length <i>n</i> from five onwards, the final approach takes 12<i>n</i> − 21 moves when <i>c</i> is below its maximum. At the maximum it takes 16<i>n</i> − 11. Each order has at least one phase that uses the shorter route. The open problem is how to reach its starting history from blank for arbitrary <i>n</i>.</p>
<p><a href="{BASE}/Door.lean">Both approaches</a> · <a href="{BASE}/OneGate.lean">Change of phase</a> · <a href="{BASE}/approach.py">Compute the target</a></p>
<h2 id="shorter572">How short can the rule be?</h2>
<p>A common rule length for all 70 orders must be at least 52. A 51-letter rule leaves only six free letters after the forced opening. That gives at most 64 words for 70 distinct orders. Each word can realise just one cyclic order.</p>
{shorter()}
<h2 id="files572">Plates and certificates</h2>
<p>The {len(allrules)} rules below include the first verified sets, the selected examples and the sources for longer constructions. Select a word length to open its plate. The onset clocks are computed independently. Lean verifies the path from blank to the proof clock and the infinite continuation.</p>
<p><a href="{BASE}/roster8.csv">All records at eight</a> · <a href="{BASE}/fixed8.csv">All 70 examples</a> · <a href="{BASE}/bounds.csv">Prefix lengths</a> · <a href="{BASE}/kernel.txt">Kernel replay</a></p>
<div class="six-groups">{''.join(details)}</div>"""
