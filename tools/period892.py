"""Interactive atlas of the period-892 blank certificates."""
from period572 import ROOT,BASE,NEW,rows,pair,exceptional,evidence
import json,sys
TEN="data/family-24/period-732"
FINAL="data/family-24/period-892"
def local(name):
    return rows('../period-892/'+name+'.csv')

def study():
    lengths=local("lengths")
    n,p=12,892
    fixed=local("fixed12")
    caps=local("bounds")
    other={int(q['order']):q for q in local('extras')}
    visits={q['rule']:q for q in local('visits')+local('extras_visits')}
    collar={q['rule']:q for q in local('collar')+local('extras_collar')}
    sys.path.insert(0,str(ROOT/TEN))
    import returns
    approach=returns.approach
    plans=returns.programs()
    by={}
    for entry in local('gates')+local('extras_gates'):by.setdefault(entry['rule'],[]).append(entry)
    cells={r["x"]+","+r["y"]:r["variable"] for r in rows("field.csv") if r["variable"]}
    def stage(d):
        start,turns=approach.last(n,d)
        field={f"{x},{y}":v for (x,y),v in approach.earlier(n,d).items()}
        return dict(start=start,turns=turns,fields=field)
    mx=max(int(r['B']) for r in caps)
    buttons=['<b>a, b</b>']+[f"<b>{v}</b>" for v in range(n-1)]
    details=[]
    summary=[]
    data=[]
    for i,r in enumerate(fixed):
        assert int(r['order'])==i
        d,e=pair(n,i);cap=caps[i];t=exceptional(n,d)
        cut='second ' if i%99==0 and i else ''
        if i%11==0:buttons.append(f'<b class="{cut.strip()}">{d[0]}, {d[1]}</b>')
        status="two blank rules" if i in other else "proved from blank"
        cls=cut+("proved added" if i in other else "proved")
        buttons.append(f'<button type="button" class="{cls}" data-order="{i}" aria-label="Order {i}, {d}, {status}" title="{i} · {d} · {status}" aria-pressed="false">{d[2]}</button>')
        rec=dict(gates=[stage(d),stage(e)],cells=cells,turns=t+exceptional(n,e),first=len(t),d=d,e=e,cases=[])
        group=[r]+([other[i]]if i in other else [])
        for row in group:
            row['folder']=FINAL
            row['module']=('Order'if row is r else 'Supply')+str(i).zfill(3)
            q={k:row[k]for k in ('rule','a','b','c','dx','dy','path','pose','full','time','folder','module','threshold')}
            q['gates']=by[q['rule']]
            z=visits[q['rule']]
            split=tuple(int(z[k])for k in 'abc')
            q['visits']=dict(observed=z['observed'],proposed=z['proposed'],clocks=list(map(int,z['clocks'].split())),
                samePairs=bool(int(z['same_pairs'])),split=split)
            u=collar[q['rule']]
            q['boundary']=[int(u[k])for k in ('F','Feast','Gpre','Gsouth','G')]
            q['programs']={k:returns.schedule(n,split,k,plans)[0]for k in plans}
            rec['cases'].append(q)
        rec.update(shortest=int(lengths[i]['shortest']),fromLength=int(lengths[i]['earliest_contiguous']),
            lower=cap['B'],length=mx,carry=cap['rule'],entry=cap['time'])
        path=FINAL+"/"+r['module']
        summary.append(f"""<tr data-line="{i}"><th scope="row"><a href="#pick-{i}">{i}</a></th><td>{d}</td><td>{e}</td><td>{len(t)} + {p-len(t)}</td>
<td><a href="{path}/plate.png">{int(r['path']):,}</a></td><td><a href="{path}.lean">{int(r['time']):,}</a></td><td>{cap['B']}</td></tr>""")
        details.append(f'<details id="pick-{i}"><summary>Order {i} · {d} and {e} · '+ ' or '.join(u["length"]for u in group)+f' letters</summary>{evidence(group)}</details>')
        data.append(rec)
    chain=local('chain')[0]
    tail=chain['rule'][75:]
    transfers=[]
    for e in [chain]+local('extend'):
        e['module']='Carry'+e['n']+'x'+e['parent']
        e['folder']=FINAL
        transfers.append(f'<details><summary>From order {e["parent"]} to period {e["period"]} · order {e["order"]}</summary>{evidence([e])}</details>')
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">24 edges</a> · <a href="period812.html">Period 812</a></p>
<h1>Period 892 · All 396 orders from blank</h1>
<p>One drawing has 792 starting phases at reference twelve. Each pair gives a different cyclic walk. All 396 occur at <strong>every rule length from 216</strong>. Choose a cell to see its measured onset, rule and proof.</p>
<p><a href="#shared">One suffix, three highways</a> · <a href="#supply">Northbound arrivals</a> · <a href="#clocks">Five free reads</a> · <a href="#table892">396 pairs</a> · <a href="#files892">Plates and proofs</a> · <a href="PERIOD892.md">Report and reproduction</a></p>
<section class="sr-console" id="lab{p}" hidden>
<div class="six-layout">
<div><h2>Select a traversal</h2>
<p>Pick a row for <i>a, b</i> and a column for <i>c</i>. Order 65 has a second blank rule. Its button is underlined in orange.</p>
<div class="six-choices" aria-label="Choose a, b and c">{''.join(buttons)}</div>
<h3 id="pair{p}"></h3>
<p id="numbers{p}"></p>
<div id="choices{p}"><label for="carrier{p}">Rule length and path onset</label><select id="carrier{p}"></select>
<code id="word{p}"></code>
<div class="six-links"><a id="save{p}" download>Download word</a> · <a id="build{p}">Inspect the entrance</a></div></div>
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
<p>The diagrams show the protected counts before the final approach. <a href="{FINAL}/gates.csv">Both phases</a> · <a href="{BASE}/field.csv">All cell formulas</a></p>
</section>
<section class="sr-console" id="shared">
<h2>One suffix, three highways</h2>
<p><a href="period972.html#shared">Extend these same 152 letters to a fourth reference</a>.</p>
<p>Put the same 152 letters after each forced prefix. The first 64 free choices come from <a href="#pick-265">order 265</a>. Another 36 bring reference fourteen into its highway. The last 52 do the same for thirteen. Once a highway has reached its exact entrance, later letters cannot disturb it.</p>
<code id="suffix892">{tail}</code>
<p><label for="padding892">Extra right turns, from 0 to 1,000 <input type="number" min="0" max="1000" value="0" id="padding892"></label></p>
<p>The <a href="{FINAL}/Shared.lean">joint theorem</a> allows any nonnegative number of extra right turns. Download the complete primitive words for this choice.</p>
<div class="six-links" id="family892"></div>
<p>These examples use the same drawing. The least period, traversal order and time to reach it all depend on the reference. The proof covers these three references.</p>
<div class="six-groups">{''.join(transfers)}</div>
<p><a href="{FINAL}/transfer.csv">Transfers before further choices</a> · <a href="{FINAL}/chain.csv">The last extension</a> · <a href="{FINAL}/extend.csv">Seven other successful extensions</a></p>
</section>
<section class="sr-console" id="clocks">
<h2>Five free reads from blank</h2>
<p>All compatible rules share the first 6<i>n</i> − 3 letters of their cyclic spelling. Each time a cell reaches a previously unused departure count, one further letter becomes relevant. The diagram starts with the four choices in the selected rule. Try another branch or change the reference length.</p>
<div class="six-layout">
<div>
<label for="size892">Reference length <output id="value892" for="size892">12</output></label>
<input type="range" id="size892" min="9" max="100" value="12">
<div class="six-lengths" id="switch892" aria-label="Toggle an earlier choice">{''.join(f'<button data-bit="{i}">L</button>'for i in range(4))}</div>
<button id="reset892">Use selected rule</button>
<p id="delay892" role="status"></p>
<p id="left892"></p>
</div>
<div>
<svg id="fork892" viewBox="0 0 420 253" role="img" aria-label="Five clocks in moves from blank"></svg>
<p>Each bar shows the time to a new read. The last column gives the gap since the previous read. The orange bar marks the fifth read.</p>
</div>
</div>
<p>A compatible rule can reach a matching unwrapped entrance only after the fifth clock. After that entrance, all departure ranks at the head are below 6<i>n</i> − 3. <a id="clock-proof892">Fifth read proof</a> · <a href="{FINAL}/clocks.csv">All branches</a> · <a href="{FINAL}/LeftRun.lean">All-left theorem</a> · <a href="{FINAL}/Cutoff.lean">Entrance bound</a></p>
<script type="application/json" id="clock-data892">{json.dumps(local('clocks'),separators=(',',':'))}</script>
</section>
<section class="sr-console" id="supply">
<h2>Where the walker enters</h2>
<p>These counts come from the selected blank trajectory before the final 123 moves of its approach. A westward step from V enters G. J lies immediately south of V.</p>
<div id="flow892" class="six-facts"></div>
<p id="flow-note892"></p>
<p><a href="{FINAL}/supply.csv">Exterior counts</a> · <a href="data/family-24/period-812/NorthSupply.lean">Northbound classification</a></p>
</section>
<section class="sr-console boundary-study" id="boundary" hidden>
<h2>Four schedules, one target</h2>
<p>Compare how many times the walker crosses F and G before reaching the same target. Each left-hand schedule starts with all protected cells empty. The two extra trips at either inlet leave the final counts unchanged.</p>
<label for="alternatives">Entries at F and G</label>
<select id="alternatives"><option value="00">11 and 11 · 133 trips</option><option value="10">13 and 11 · 135 trips</option><option value="01">11 and 13 · 135 trips</option><option value="11">13 and 13 · 137 trips</option></select>
<p id="trip-about"></p>
<div class="six-layout">
<div>
<h3>Prescribed order</h3>
<svg id="ideal" viewBox="0 0 382 314" role="img" aria-label="Prescribed visits to the protected cells"></svg>
<p id="ideal-result"></p>
</div>
<div>
<h3 id="compared">From blank</h3>
<svg id="actual" viewBox="0 0 382 314" role="img" aria-label="Observed visits to the protected cells"></svg>
<p id="actual-result"></p>
</div>
</div>
<label for="trip-position" id="trip-caption"></label>
<input type="range" min="0" id="trip-position" aria-label="Completed trips">
<div class="sr-lengths" id="trip-keys"><button data-trip="start">Empty</button><button data-trip="-1" aria-label="Previous trip">−1</button><button data-trip="compare">First difference</button><button data-trip="1" aria-label="Next trip">+1</button><button data-trip="end">Target</button></div>
<p id="trip-verdict"></p>
<p>The diagrams count departures. Letters A to H mark the inlets. The dark ring marks the first cell of the most recent trip. A trip starts when the walker enters the region and finishes when it steps out. The orange line marks the last trip, with repeated circuits drawn over each other. The prescribed order specifies where to return each time. Only blank records supply measured return clocks. The seeded construction is available as a separate download.</p>
<div class="six-links"><a id="trip-json" download>Download both schedules</a> · <a href="{FINAL}/visits.csv">Primary observations</a> · <a href="{FINAL}/extras_visits.csv">Additional observations</a> · <a href="{TEN}/returns.py">Seed compiler</a> · <a id="alternative-proof">Schedule proof</a> · <a href="{NEW}/Supply.lean">Sufficiency proof</a> · <a href="{NEW}/Lock.lean">Why late changes fail</a></div>
</section>
<section class="sr-console" id="carry{p}" hidden>
<h2>Choose the extra turns</h2>
<p id="prefix{p}"></p>
<label for="tail{p}">Free letters · enter any sequence of L and R</label>
<input id="tail{p}" type="text" value="LRRLLRLR" maxlength="2048" spellcheck="false" autocapitalize="characters">
<p id="report{p}" role="status"></p>
<code id="encoded{p}"></code>
<div class="six-links"><a id="download{p}" download>Download this rule</a> · <a href="{FINAL}/All892.lean">All 396 orders</a></div>
</section>
<script type="application/json" id="data{p}">{json.dumps(data,separators=(',',':'))}</script>
<script defer src="period572.js"></script>

<h2 id="table892">The 396 orders</h2>
<p>The smaller of 99<i>a</i> + 11<i>b</i> + <i>c</i> and its complement to 791 identifies the order. Each row links its primary plate and Lean certificate. The last column gives a sufficient rule length.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Period-892 orders"><table><thead><tr><th>Order</th><th>First block</th><th>Second block</th><th>Moves</th><th>Path onset</th><th>Proved from</th><th>All lengths from</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
<h2 id="files892">Plates and certificates</h2>
<p><a href="{FINAL}/orders.csv">Index</a> · <a href="{FINAL}/fixed12.csv">Blank records</a> · <a href="{FINAL}/extras.csv">One further rule</a> · <a href="{FINAL}/lengths.csv">Lengths for each approach</a> · <a href="{FINAL}/kernel.txt">Kernel replay</a> · <a href="{FINAL}/All892.lean">Combined proof</a></p>
<div class="six-groups">{''.join(details)}</div>"""
