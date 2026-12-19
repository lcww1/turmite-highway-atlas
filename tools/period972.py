"""Interactive atlas of the period-972 blank certificates."""
from period572 import ROOT,BASE,NEW,rows,pair,exceptional,evidence
import json,sys
TEN="data/family-24/period-732"
FINAL="data/family-24/period-972"
def local(name):
    return rows('../period-972/'+name+'.csv')

def study():
    lengths=local("lengths")
    n,p=13,972
    fixed=local("fixed13")
    caps=local("bounds")
    other={}
    visits={q['rule']:q for q in local('visits')}
    collar={q['rule']:q for q in local('collar')}
    sys.path.insert(0,str(ROOT/TEN))
    import returns
    approach=returns.approach
    plans=returns.programs()
    by={}
    for entry in local('gates'):by.setdefault(entry['rule'],[]).append(entry)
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
        cut='second ' if i%120==0 and i else ''
        if i%12==0:buttons.append(f'<b class="{cut.strip()}">{d[0]}, {d[1]}</b>')
        status="two blank rules" if i in other else "proved from blank"
        cls=cut+("proved added" if i in other else "proved")
        buttons.append(f'<button type="button" class="{cls}" data-order="{i}" aria-label="Order {i}, {d}, {status}" title="{i} · {d} · {status}" aria-pressed="false">{d[2]}</button>')
        rec=dict(gates=[stage(d),stage(e)],cells=cells,turns=t+exceptional(n,e),first=len(t),d=d,e=e,cases=[])
        group=[r]+([other[i]]if i in other else [])
        for row in group:
            row['folder']=FINAL
            row['module']='Ref13x'+str(i).zfill(3)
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
<td><a href="{path}/plate.png">{int(r['path']):,}</a></td><td><a href="{path}.lean">{int(r['time']):,}</a></td><td>{rec['fromLength']}</td></tr>""")
        details.append(f'<details id="pick-{i}"><summary>Order {i} · {d} and {e} · '+ ' or '.join(u["length"]for u in group)+f' letters</summary>{evidence(group)}</details>')
        data.append(rec)
    fourth=local("fourth")[0]
    more=local("branches")

    transfers=[]
    for e in more+[fourth]:
        e['module']='Shared15x265' if e is fourth else 'Branch'+e["parent"]
        e['folder']=FINAL
        transfers.append(f'<details><summary>Order {e["order"]} · {len(e["rule"])-239} new letters · entrance at {int(e["time"]):,}</summary><code>{e["rule"][239:]}</code>{evidence([e])}</details>')
    lock=local('locked')
    shortest=min(lock,key=lambda r:len(r['added']))
    least=min(len(r['rule'])-239 for r in more)
    outcomes=[(r["added"],r["period"],r["full"])for r in lock]+[(r["rule"][239:],"1132",r["full"])for r in more]
    best=min(more,key=lambda r:(len(r["rule"]),int(r["time"])))
    tail=best["rule"][87:]
    total=len(lock)
    blocked=sum(1<<(28-len(r['added'])) for r in lock)
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">24 edges</a> · <a href="period892.html">Period 892</a></p>
<h1>Period 972 · All 540 orders from blank</h1>
<p><a href="period1052.html#shared">Both continuations now work through reference sixteen.</a></p>
<p>One drawing has 1,080 starting phases at reference thirteen. Each pair gives a different cyclic walk. All 540 occur at <strong>every rule length from 336</strong>. Choose a cell to see its measured onset, rule and proof.</p>
<p><a href="#shared">One suffix, four highways</a> · <a href="#supply">Inlet counts</a> · <a href="#boundary">Compare schedules</a> · <a href="#carry972">Add letters</a> · <a href="#table972">All orders</a> · <a href="#files972">Evidence</a></p>
<section class="sr-console" id="lab{p}" hidden>
<div class="six-layout">
<div><h2>Select a traversal</h2>
<p>Pick a row for <i>a, b</i> and a column for <i>c</i>. The table stops halfway through the possible phases because each order pairs two phases.</p>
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
<h2>One suffix, four highways</h2>
<p>Keep <a href="period892.html#shared">the original 152 letters</a>. At reference fifteen the walker first needs another turn at move 92,253, facing west at (3, −8). The letters in orange extend the suffix. Choose a continuation and the number of extra right turns to download four primitive rules.</p>
<p id="choose972" hidden><label for="branch972">Continuation at reference fifteen </label><select id="branch972">
<option value="{tail[152:]}" data-module="{best['module']}" data-proof="Short" data-index="{best['order']}" data-step="{int(best['time']):,}">28 letters · order 489</option>
<option value="{fourth['rule'][239:]}" data-module="{fourth['module']}" data-proof="Four" data-index="{fourth['order']}" data-step="{int(fourth['time']):,}">29 letters · order 476</option>
</select></p>
<code id="suffix972">{tail[:152]}<strong>{tail[152:]}</strong></code>
<p><label for="padding972">Extra right turns, from 0 to 1,000 <input type="number" min="0" max="1000" value="0" id="padding972"></label></p>
<div class="six-links" id="family972"></div>
<div class="sr-scroll"><table><thead><tr><th>Reference</th><th>Order</th><th>Period</th><th>Entrance</th><th>Free letters used</th></tr></thead><tbody>
<tr><td>12</td><td><a href="period892.html#pick-265">265</a></td><td>892</td><td>22,230</td><td>64</td></tr>
<tr><td>13</td><td><a href="data/family-24/period-892/Carry13x265/plate.png">11</a></td><td>972</td><td>115,283</td><td>152</td></tr>
<tr><td>14</td><td><a href="data/family-24/period-892/Carry14x265/plate.png">115</a></td><td>1,052</td><td>46,650</td><td>100</td></tr>
<tr><td>15</td><td><a id="last972" href="{FINAL}/Branch1/plate.png">489</a></td><td>1,132</td><td id="clock972">217,575</td><td id="used972">180</td></tr>
</tbody></table></div>
<p><a id="joint972" href="{FINAL}/Short.lean">Proof for every padding length</a> · <a href="{FINAL}/Splice.lean">When histories can share a suffix</a>. The row for thirteen uses a different approach from the primary atlas plate.</p>
<h3>Why are 28 more choices needed?</h3>
<p>We explored all 268,435,456 ways to add 28 choices. The shortest success needs <strong>{least} new choices</strong> to reach the exact entrance without wrapping. The test concerns this fixed prefix. It allows another letter only when the walker asks for one.</p>
<div class="six-groups">{''.join(transfers)}</div>
<h3>When no later choice can help</h3>
<p>For example, append <code>{shortest["added"]}</code>. The walker settles into period {shortest["period"]} and never asks for another letter. We found {total:,} such prefixes covering {blocked:,} of the 28-letter possibilities. Each is checked by comparing counts along every ray the translated path will use.</p>
<section id="choices15" hidden>
<h3>Try a continuation</h3>
<p>Start after the 152 shared letters. Choose the next letter or load an example. The counts cover all ways to fill the remaining places up to 28.</p>
<div class="sr-lengths"><button type="button" id="win15">Shortest example</button><button type="button" id="stop15">Competing highway</button><button type="button" id="clear15">Start again</button></div>
<code id="bits15"></code>
<div class="sr-lengths"><button type="button" id="left15">Add L</button><button type="button" id="right15">Add R</button><button type="button" id="back15">Undo</button></div>
<div id="outcomes15" class="six-facts"></div>
<p id="decision15" role="status"></p>
<p><a href="{FINAL}/Short.lean">Joint proof for {least} added choices</a> · <a href="{FINAL}/Branch{best['parent']}/plate.png">Plate of order {best['order']}</a></p>
<script type="application/json" id="forks15">{json.dumps([best['rule'][239:],shortest['added'],outcomes],separators=(',',':'))}</script>
</section>
<p><a href="{FINAL}/depth28.csv">All 256 subtrees</a> · <a href="{FINAL}/locked.csv">Competing highways</a> · <a href="{FINAL}/branches.csv">Successful continuations</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.50.0/PERIOD972.md">Report and limits</a></p>
</section>
<section class="sr-console" id="supply">
<h2>Where the walker enters</h2>
<p>These counts come from the selected blank trajectory before the final 135 moves of its approach. A westward step from V enters G. J lies immediately south of V.</p>
<div id="flow972" class="six-facts"></div>
<p id="flow-note972"></p>
<p><a href="{FINAL}/collar.csv">Exterior counts</a> · <a href="data/family-24/period-812/NorthSupply.lean">Northbound classification</a></p>
</section>
<section class="sr-console boundary-study" id="boundary" hidden>
<h2>Four schedules, one target</h2>
<p>Compare how many times the walker crosses F and G before reaching the same target. Each left-hand schedule starts with all protected cells empty. The two extra trips at either inlet leave the final counts unchanged.</p>
<label for="alternatives">Entries at F and G</label>
<select id="alternatives"><option value="00">12 and 12 · 145 trips</option><option value="10">14 and 12 · 147 trips</option><option value="01">12 and 14 · 147 trips</option><option value="11">14 and 14 · 149 trips</option></select>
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
<div class="six-links"><a id="trip-json" download>Download both schedules</a> · <a href="{FINAL}/visits.csv">Primary observations</a> · <a href="{TEN}/returns.py">Seed compiler</a> · <a id="alternative-proof">Schedule proof</a> · <a href="{NEW}/Supply.lean">Sufficiency proof</a> · <a href="{NEW}/Lock.lean">Why late changes fail</a></div>
</section>
<section class="sr-console" id="carry{p}" hidden>
<h2>Choose the extra turns</h2>
<p id="prefix{p}"></p>
<label for="tail{p}">Free letters · enter any sequence of L and R</label>
<input id="tail{p}" type="text" value="LRRLLRLR" maxlength="2048" spellcheck="false" autocapitalize="characters">
<p id="report{p}" role="status"></p>
<code id="encoded{p}"></code>
<div class="six-links"><a id="download{p}" download>Download this rule</a> · <a href="{FINAL}/All972.lean">All 540 orders</a></div>
</section>
<script type="application/json" id="data{p}">{json.dumps(data,separators=(',',':'))}</script>
<script defer src="period572.js"></script>

<h2 id="table972">The 540 orders</h2>
<p>The smaller of 120<i>a</i> + 12<i>b</i> + <i>c</i> and its complement to 1,079 identifies the order. Each row links its primary plate and Lean certificate. The last column gives the start of the uninterrupted range of lengths that reproduce the recorded history. It includes cyclic wraparound, as in order 499 at lengths 336 and 337.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Period-972 orders"><table><thead><tr><th>Order</th><th>First block</th><th>Second block</th><th>Moves</th><th>Path onset</th><th>Proved from</th><th>All lengths from</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
<h2 id="files972">Plates and certificates</h2>
<p><a href="{FINAL}/orders.csv">Index</a> · <a href="{FINAL}/fixed13.csv">Blank records</a> · <a href="{FINAL}/lengths.csv">Lengths for each approach</a> · <a href="{FINAL}/kernel.txt">Kernel replay</a> · <a href="{FINAL}/All972.lean">Combined proof</a></p>
<div class="six-groups">{''.join(details)}</div>"""
