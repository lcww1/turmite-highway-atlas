"""Build the period-572 and period-652 studies with the rule files and turns embedded for offline use."""
from pathlib import Path
import csv,json
from itertools import product
from verify_exceptions import exceptional

BASE="data/family-24/period-572"
NEW="data/family-24/period-652"
ROOT=Path(__file__).resolve().parents[1]


def rows(name):
    with (ROOT/BASE/name).open() as f:
        return list(csv.DictReader(f))


def stem(r):
    if "module" in r:return r["module"]
    return f"Small{r['length']}x{r['path']}"


def pair(n,i):
    a,b,c=list(product(range(n-4),range(n-3),range(n-1)))[i]
    return (a,b,c),(n-5-a,n-4-b,n-2-c)


def evidence(group):
    tr=[]
    for r in group:
        path=r.get("folder",BASE)+"/"+stem(r)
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


def study(n=8):
    assert n in (8,9)
    p=80*n-68
    folder=NEW if n==9 else BASE
    letters=["eight","nine"][n-8]
    prior=p-80
    fixed=rows(f"../period-652/fixed{n}.csv")
    total=len(fixed)
    label=" or ".join(map(str,sorted({int(q["length"])for q in fixed})))
    caps=rows(f"../period-{p}/bounds.csv")
    allrules=[]
    for section,table in [(BASE,"roster8.csv"),(NEW,"roster8.csv")] if n==8 else [(NEW,"roster9.csv")]:
        for r in rows("../"+section.split("/")[-1]+"/"+table):
            r["folder"]=section
            allrules.append(r)
    ten="data/family-24/period-732"
    if n==9:
        allrules.extend(dict(r,folder=ten)for r in rows("../period-732/extras9.csv"))
        allrules.extend(dict(r,folder="data/family-24/central-732") for r in rows("../central-732/east9.csv"))
    visits={q['rule']:q for q in rows("../period-652/visits.csv")+rows("../period-732/alternate.csv")+rows("../central-732/east_visits.csv")}
    import sys
    sys.path.insert(0,str(ROOT/BASE))
    import approach
    by={}
    for entry in rows("gates.csv")+rows("../period-652/gates.csv")+rows("../period-732/extra_gates.csv")+rows("../central-732/east_gates.csv"):
        by.setdefault(entry["rule"],[]).append(entry)
    cells={r["x"]+","+r["y"]:r["variable"] for r in rows("field.csv") if r["variable"]}
    def stage(d):
        start,turns=approach.last(n,d)
        field={f"{x},{y}":v for (x,y),v in approach.earlier(n,d).items()}
        return dict(start=start,turns=turns,fields=field)
    mx=max(int(r["B"]) for r in caps)
    buttons=['<b>a, b</b>']+[f"<b>{v}</b>" for v in range(n-1)]
    details=[]
    summary=[]
    data=[]
    for i,(r,cap) in enumerate(zip(fixed,caps,strict=True)):
        d,e=pair(n,i)
        t=exceptional(n,d)
        group=sorted([q for q in allrules if int(q['order'])==i],
                     key=lambda q:(q['rule']!=r['rule'],int(q['length']),int(q['path'])))
        assert r['rule']==group[0]['rule']
        g=[{k:q[k] for k in ('rule','a','b','c','dx','dy','path','pose','full','time','folder')} for q in group]
        for q in g:
            q["gates"]=by[q["rule"]]
            z=visits[q["rule"]]
            q["visits"]=dict(observed=z["observed"],proposed=z["proposed"],
                clocks=list(map(int,z["clocks"].split())),samePairs=bool(int(z["same_pairs"])),
                split=[int(z[k]) for k in "abc"])
        data.append(dict(gates=[stage(d),stage(e)],cells=cells,turns=t+exceptional(n,e),first=len(t),d=d,e=e,lower=cap['B'],cases=g,
                         carry=cap['rule'],entry=cap['time'],length=mx))
        cut=' class="second"' if i//(n-1) in range(n-3,total,n-3) else ''
        if i%(n-1)==0:buttons.append(f'<b{cut}>{d[0]}, {d[1]}</b>')
        buttons.append(f'<button type="button"{cut} data-order="{i}" aria-label="Select {d}" title="{d}" aria-pressed="false">{d[2]}</button>')
        path=group[0]["folder"]+"/"+stem(r)
        summary.append(f"""<tr data-line="{i}"><th scope="row"><a href="#pick-{i}">{d}</a></th>
<td>{e}</td><td>{len(t)} + {p-len(t)}</td><td><a href="{path}/plate.png">{int(r['path']):,}</a></td>
<td><a href="{path}.lean">{int(r['time']):,}</a></td><td><a href="{folder}/Bound{i:02}.lean">{cap['B']}</a></td></tr>""")
        details.append(f'<details id="pick-{i}"><summary>{d} and {e} · {len(group)} verified {"rules" if len(group)>1 else "rule"}</summary>{evidence(group)}</details>')
    extra=('<h3>Two clocks, the same 85 trips</h3><p>Both <a href="#pick-66">72-letter rules for order 66</a> use the same 85 inlets in exactly the same order. Their first protected entries occur at moves 153,058 and 181,215. Only seven intervals between arrivals differ. From the start of trip 25 to the start of trip 26 takes 27,870 moves in the first run and 18 moves in the second. Both produce the same local counts.</p>'+shorter()) if n==8 else '<p><a href="period572.html">Inspect the 70 shorter orders</a>.</p>'
    more='<a href="period652.html">Period 652</a> · ' if n==8 else ''
    files=f'<a href="{NEW}/roster{n}.csv">New records at {letters}</a>'
    if n==8:files+=f' · <a href="{BASE}/roster8.csv">Earlier examples at eight</a>'
    if n==9:
        files+=f' · <a href="{ten}/extras9.csv">Four exterior exceptions</a> · <a href="data/family-24/central-732/east9.csv">New 138-letter case</a>'
        more='<a href="period732.html">Period 732</a> · <a href="PERIOD732.md">F counterexamples</a> · '
    proof="Direct"+str(n)
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">24 edges</a> · <a href="period{prior}.html">Period {prior}</a></p>
<h1>All {total} period-{p} orders</h1>
<p>Each order has a primitive rule of {label} letters that starts on a blank grid. Every order also occurs at every length from <strong>{mx}</strong> onwards. The reference length is {letters}.</p>
<p>{more}<a href="#boundary">Compare preparations</a> · <a href="#approach{p}">Final approach</a> · <a href="#table{p}">All {total} pairs</a> · <a href="#files{p}">Plates and proofs</a> · <a href="{NEW}/{proof}.lean">Lean theorem</a> · <a href="PERIOD652.md">Report and reproduction</a></p>
<section class="sr-console" id="lab{p}" hidden>
<div class="six-layout">
<div><h2>Choose the first block</h2>
<p>Pick a row for <i>a, b</i> and a column for <i>c</i>.</p>
<div class="six-choices" aria-label="Choose a, b and c">{''.join(buttons)}</div>
<h3 id="pair{p}"></h3>
<p id="numbers{p}"></p>
<label for="carrier{p}">Rule length and path onset</label><select id="carrier{p}"></select>
<code id="word{p}"></code>
<div class="six-links"><a id="save{p}" download>Download word</a> · <a id="build{p}">Inspect the entrance</a></div>
</div>
<div><svg id="walk{p}" viewBox="0 0 432 350" role="img" aria-label="Traversal in the east-facing frame"></svg>
<div class="six-status"><strong id="tick{p}"></strong><span id="head{p}"></span></div>
<input type="range" id="phase{p}" min="0" max="{p}" value="254" aria-label="Completed moves">
<div class="sr-lengths" id="steps{p}"><button data-go="0">Start</button><button data-go="back" aria-label="Previous move">−1</button><button data-go="boundary">Block 2</button><button data-go="next" aria-label="Next move">+1</button><button data-go="{p}">End</button></div>
<p class="six-caption">Teal shows block one and orange block two. The arrow starts facing east. Change order without moving the slider to compare positions.</p></div></div>
<div id="facts{p}" class="six-facts"></div><p id="source{p}"></p><div class="six-links" id="links{p}"></div>
</section>
<section id="approach{p}" hidden class="sr-console">
<div class="six-layout">
<div>
<h2 id="gate-title{p}"></h2>
<p>Switch between the two phases of this order. The numbers count earlier departures, before taking any remainder. A triangle marks the heading.</p>
<div class="sr-lengths" id="gates{p}" aria-label="Select the entrance phase"><button></button><button></button></div>
<p id="gate-info{p}"></p>
<p id="deduct{p}"></p>
<p>Each parameter subtracts its value from all four sites of the matching square. This is the complete dependence on the split at the entrance. At the earlier start of a {12*n-21}-move approach, the same three squares determine the history.</p>
<p id="mass{p}"></p>
</div>
<div>
<svg id="board{p}" viewBox="0 0 378 298" role="img" aria-label="Departure counts during the final approach"></svg>
<div class="six-status"><strong id="gate-count{p}"></strong><span id="gate-head{p}"></span></div>
<input type="range" id="gate-phase{p}" min="0" max="{12*n-21}" value="0" aria-label="Approach moves">
<div class="sr-lengths" id="gate-steps{p}"><button data-move="start">Start</button><button data-move="-1" aria-label="Previous approach move">−1</button><button data-move="1" aria-label="Next approach move">+1</button><button data-move="finish">Entrance</button></div>
<p id="gate-clock{p}"></p>
</div></div>
<p>The diagram shows the part of the protected rays where a nonzero count can occur. Sites farther ahead must be untouched. <a href="{NEW}/gates.csv">New approach clocks</a> · <a href="{BASE}/gates.csv">Earlier approach clocks</a> · <a href="{BASE}/field.csv">All cell formulas</a> · <a href="{BASE}/Stencil.lean">Lean theorem</a></p>
</section>
<section class="sr-console boundary-study" id="boundary" hidden>
<h2>Eight ways into the protected region</h2>
{"" if n!=9 else '<p>Orders <a href="#pick-49">49</a> and <a href="#pick-104">104</a> have additional rules that enter F ten times. Select the 138-letter example for order 104 to inspect the <a href="CENTRAL732.md#what-a-change-at-g-would-require">22 visits east of the G predecessor</a>. <a href="PERIOD732.md">Read the result</a>.</p>'}
<p id="trip-about"></p>
<div class="six-layout">
<div>
<h3>Prescribed order</h3>
<svg id="ideal" viewBox="0 0 382 314" role="img" aria-label="Prescribed visits to the protected cells"></svg>
<p id="ideal-result"></p>
</div>
<div>
<h3>From blank</h3>
<svg id="actual" viewBox="0 0 382 314" role="img" aria-label="Observed visits to the protected cells"></svg>
<p id="actual-result"></p>
</div>
</div>
<label for="trip-position" id="trip-caption"></label>
<input type="range" min="0" id="trip-position" aria-label="Completed trips">
<div class="sr-lengths" id="trip-keys"><button data-trip="start">Empty</button><button data-trip="-1" aria-label="Previous trip">−1</button><button data-trip="compare">First difference</button><button data-trip="1" aria-label="Next trip">+1</button><button data-trip="end">Target</button></div>
<p id="trip-verdict"></p>
<p>The diagrams count departures. Letters A to H mark the inlets. The dark ring marks the first cell of the most recent trip. A trip starts when the walker enters the region and finishes when it steps out. The orange line marks the last trip, with repeated circuits drawn over each other. The prescribed order specifies where to return each time. Only the blank run includes the intervening moves outside.</p>
<div class="six-links"><a id="trip-json" download>Download both schedules</a> · <a href="{NEW}/visits.csv">Original observations</a> · <a href="{ten}/alternate.csv">Four further observations</a> · <a href="{NEW}/Supply.lean">Sufficiency proof</a> · <a href="{NEW}/Lock.lean">Why late changes fail</a></div>
</section>
<section class="sr-console" id="carry{p}" hidden>
<h2>Choose the extra turns</h2>
<p id="prefix{p}"></p>
<label for="tail{p}">Free letters · enter any sequence of L and R</label>
<input id="tail{p}" type="text" value="LRRLLRLR" maxlength="2048" spellcheck="false" autocapitalize="characters">
<p id="report{p}" role="status"></p>
<code id="encoded{p}"></code>
<div class="six-links"><a id="download{p}" download>Download this rule</a> · <a href="{folder}/{'Tails9' if n==9 else 'AllTails'}.lean">Proof for all {total} orders</a> · <a href="data/family-24/period-492/Diversity.lean">General theorem</a></div>
</section>
<script type="application/json" id="data{p}">{json.dumps(data,separators=(',',':'))}</script>
<script defer src="period572.js"></script>
<h2 id="table{p}">A rule for each order</h2>
<p>Each row gives one proved rule. The two blocks exchange under a change of phase. The path clock links to a plate. The proof clock links to the Lean certificate. The last column gives the sufficient length for a separate construction.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Period-{p} orders">
<table><thead><tr><th>First block</th><th>Second block</th><th>Moves</th><th>Path onset</th><th>Proved from</th><th>All lengths from</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
<h2>Three cells distinguish {2*total} starting phases</h2>
<p>At a valid entrance, read the earlier departures at (−4, −3), (−2, −5) and (3, −3). Subtract them from {4*n-6}, {4*n-5} and {n-2} to recover <i>a</i>, <i>b</i> and <i>c</i>. The entire history on the thirteen forward rays must also agree.</p>
<p>For every reference length <i>n</i> from five onwards, the final approach takes 12<i>n</i> − 21 moves when <i>c</i> is below its maximum. At the maximum it takes 16<i>n</i> − 11. Each order has at least one phase that uses the shorter route. The open problem is how to reach its starting history from blank for arbitrary <i>n</i>.</p>
<p><a href="{BASE}/Door.lean">Both approaches</a> · <a href="{BASE}/OneGate.lean">Change of phase</a> · <a href="{BASE}/approach.py">Compute the target</a></p>
<h2 id="shorter{p}">How short can the rule be?</h2>
<p>A common rule length for all {total} orders must be at least {6*n+4}. A {6*n+3}-letter rule leaves only six free letters after the forced opening. That gives at most 64 words for {total} distinct orders. Each word can realise just one cyclic order.</p>
{extra}
<h2 id="files{p}">Plates and certificates</h2>
<p>The {len(allrules)} rules below have measured onset clocks. Select a word length to open its plate. Lean verifies the path from blank to the proof clock and the infinite continuation.</p>
<p>{files} · <a href="{NEW}/fixed{n}.csv">All {total} examples</a> · <a href="{folder}/bounds.csv">Prefix lengths</a> · <a href="{NEW}/kernel.txt">Kernel replay</a></p>
<div class="six-groups">{''.join(details)}</div>"""
