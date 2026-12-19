"""Interactive atlas of the period-1052 blank certificates."""
from period572 import ROOT,BASE,NEW,rows,pair,exceptional,evidence
import json,sys
TEN="data/family-24/period-732"
FINAL="data/family-24/period-1052"
def local(name):
    return rows('../period-1052/'+name+'.csv')

def study():
    lengths=local("lengths")
    n,p=14,1052
    fixed=local("fixed14")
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
        cut='second ' if i%143==0 and i else ''
        if i%13==0:buttons.append(f'<b class="{cut.strip()}">{d[0]}, {d[1]}</b>')
        status="two blank rules" if i in other else "proved from blank"
        cls=cut+("proved added" if i in other else "proved")
        buttons.append(f'<button type="button" class="{cls}" data-order="{i}" aria-label="Order {i}, {d}, {status}" title="{i} · {d} · {status}" aria-pressed="false">{d[2]}</button>')
        rec=dict(gates=[stage(d),stage(e)],cells=cells,turns=t+exceptional(n,e),first=len(t),d=d,e=e,cases=[])
        group=[r]+([other[i]]if i in other else [])
        for row in group:
            row['folder']=FINAL
            row['module']='Ref14x'+str(i).zfill(3)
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
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">24 edges</a> · <a href="period972.html">Period 972</a></p>
<h1>Period 1,052 · All 715 orders from blank</h1>
<p><a href="period1132.html#shared">All three shortest suffixes now work through reference seventeen with extra letters.</a></p>
<p>One drawing has 1,430 starting phases at reference fourteen. Each pair gives a different cyclic walk. All 715 occur at <strong>every rule length from 335</strong>. Choose a cell to see its measured onset, rule and proof.</p>
<p><a href="#shared">One suffix, five highways</a> · <a href="#supply">Inlet counts</a> · <a href="#boundary">Compare schedules</a> · <a href="#carry1052">Add letters</a> · <a href="#table1052">All orders</a> · <a href="#files1052">Evidence</a></p>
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
{sixteen()}
<section class="sr-console" id="supply">
<h2>Where the walker enters</h2>
<p>These counts come from the selected blank trajectory before the final 147 moves of its approach. A westward step from V enters G. J lies immediately south of V.</p>
<div id="flow1052" class="six-facts"></div>
<p id="flow-note1052"></p>
<p><a href="{FINAL}/collar.csv">Exterior counts</a> · <a href="data/family-24/period-812/NorthSupply.lean">Northbound classification</a></p>
</section>
<section class="sr-console boundary-study" id="boundary" hidden>
<h2>Four schedules, one target</h2>
<p>Compare how many times the walker crosses F and G before reaching the same target. Each left-hand schedule starts with all protected cells empty. The two extra trips at either inlet leave the final counts unchanged.</p>
<label for="alternatives">Entries at F and G</label>
<select id="alternatives"><option value="00">13 and 13 · 157 trips</option><option value="10">15 and 13 · 159 trips</option><option value="01">13 and 15 · 159 trips</option><option value="11">15 and 15 · 161 trips</option></select>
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
<div class="six-links"><a id="download{p}" download>Download this rule</a> · <a href="{FINAL}/All1052.lean">All 715 orders</a></div>
</section>
<script type="application/json" id="data{p}">{json.dumps(data,separators=(',',':'))}</script>
<script defer src="period572.js"></script>

<h2 id="table1052">The 715 orders</h2>
<p>The smaller of 143<i>a</i> + 13<i>b</i> + <i>c</i> and its complement to 1,429 identifies the order. Each row links its primary plate and Lean certificate. The last column gives the start of the uninterrupted range of lengths that reproduce the recorded history. It includes cyclic wraparound, as in order 160 at lengths 335, 336 and 337.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Period-1052 orders"><table><thead><tr><th>Order</th><th>First block</th><th>Second block</th><th>Moves</th><th>Path onset</th><th>Proved from</th><th>All lengths from</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
<h2 id="files1052">Plates and certificates</h2>
<p><a href="{FINAL}/orders.csv">Index</a> · <a href="{FINAL}/fixed14.csv">Blank records</a> · <a href="{FINAL}/lengths.csv">Lengths for each approach</a> · <a href="{FINAL}/kernel.txt">Kernel replay</a> · <a href="{FINAL}/All1052.lean">Combined proof</a></p>
<div class="six-groups">{''.join(details)}</div>"""

def sixteen():
    out=[]
    def add(q,mod,proof,short=False):
        old=int(q['parent']);word=q["rule"][:293] if short else q["rule"]
        order=int(q['order'])
        out.append(dict(old=old,tail=word[93:],order=order,t=int(q["time"]),path=int(q["path"]),full=int(q["full"]),
            mod=mod,proof=proof,wrap=short,shift=[int(q["dx"]),int(q["dy"])]))
    first,second=local("fifth")

    details=[]
    for q in [first,second]:
        q.update(module='Plus'+q['parent'],folder=FINAL)
    group=[first,second]
    reports={}
    for size,depth in [(180,26),(181,27)]:
        stem=f't{size}d{depth}'
        targets=local(stem+'success')
        locks=local(stem+'out')
        more=local('more'+str(size))if (ROOT/FINAL/f'more{size}.csv').exists()else []
        for q in more:q.update(module='Case'+str(size)+'x'+q['source'][5:],folder=FINAL)
        if more:add(more[0],more[0]['module'],'Top'+str(size))
        group.extend(more)
        wins=[[r['added'],1212] for r in targets]
        ends=wins+[[r['added'],int(r['period'])]for r in locks]
        reports[size]=[depth,ends,min((r[0]for r in wins),key=len,default=''),min((r['added']for r in locks),key=len,default='')]
    add(local('more181')[1],'Case181x2','Twin')
    add(first,'Plus180','Five180')
    add(second,'Plus181','Five181')
    third=local('variant')[0]
    add(third,'Via479','Third')
    add(third,'Via479','Third',True)
    third.update(module='Via479',folder=FINAL)
    group.append(third)
    for q in sorted(group,key=lambda r:(int(r['parent']),int(r['length']),int(r['time']))):
        details.append(f'<details><summary>From {q["parent"]} · +{int(q["length"])-93-int(q["parent"])} letters · order {q["order"]} · entrance {int(q["time"]):,}</summary><code>{q["rule"][93+int(q["parent"]):]}</code>{evidence([q])}</details>')
    locked=[]
    for q in local('competing'):
        p=q['period']
        path=FINAL+'/Block'+p
        locked.append(f'<tr><td><a href="{path}/plate.png">{int(p):,}</a></td><td>{int(q["path"]):,}</td><td>{int(q["full"]):,}</td><td>{int(q["time"]):,}</td><td><a href="{path}/trace.csv">Trace</a> · <a href="shapes/{q["shape_id"][:20]}.html">Drawing</a></td></tr>')
    options=[]
    for i,r in enumerate(out):
        suffix=" · cyclic wrap" if r["wrap"] else ""
        options.append(f'<option value="{i}">{r["old"]} + {len(r["tail"])-r["old"]} · order {r["order"]} · {r["t"]:,} moves{suffix}</option>')
    return f"""<section class="sr-console" id="shared">
<h2>One suffix, five highways</h2>
<p>Start with either of the <a href="period972.html#shared">two previous suffixes</a>. At reference sixteen both walkers ask for their next choice at (3, −8). One arrives from the west at move 124,629, the other from the east at 129,737. Both can reach order 554. Each needs at least 25 new choices to enter the family without wrapping. The first three options show every minimum continuation.</p>
<p><label for="branch1052">Letters kept and added </label><select id="branch1052">{''.join(options)}</select></p>
<code id="suffix1052">{out[0]['tail'][:180]}<strong>{out[0]['tail'][180:]}</strong></code>
<p id="explain16" aria-live="polite"></p>
<p><label for="padding1052">Extra right turns from 0 to 1,000 <input type="number" min="0" max="1000" value="0" id="padding1052"></label></p>
<div class="six-links" id="family1052"></div>
<div class="sr-scroll"><table><thead><tr><th>Reference</th><th>Order</th><th>Least period</th><th>Proved entrance</th></tr></thead><tbody>
<tr><td>12</td><td><a href="period892.html#pick-265">265</a></td><td>892</td><td>22,230</td></tr>
<tr><td>13</td><td><a href="data/family-24/period-892/Carry13x265/plate.png">11</a></td><td>972</td><td>115,283</td></tr>
<tr><td>14</td><td><a href="data/family-24/period-892/Carry14x265/plate.png">115</a></td><td>1,052</td><td>46,650</td></tr>
<tr><td>15</td><td><a id="prior16" href="data/family-24/period-972/Branch1/plate.png">489</a></td><td>1,132</td><td id="time15">217,575</td></tr>
<tr><td>16</td><td><a id="plate16" href="{FINAL}/Case180x1/plate.png">569</a></td><td>1,212</td><td id="time16">252,114</td></tr>
</tbody></table></div>
<p><a id="joint1052" href="{FINAL}/Top180.lean">Lean proof for all five references</a> · <a href="{FINAL}/wrap.csv">Eight spellings of order 479</a> · <a href="#sixteen-records">All reference-sixteen plates</a></p>
<h3>How many letters must be written?</h3>
<p>Order 479 uses 26 choices after the alternative 181-letter suffix. Its last seven left turns can come from the beginning of the rule. Select the 19-letter addition to download all five shortened words. The 293-letter rule at reference sixteen reaches the same entrance as its 300-letter version.</p>
<h3 id="choices16">Where can a prefix lead?</h3>
<p>The two finite searches cover all choices to depth 26 and 27 respectively, without wrapping. A prefix may reach the target, commit to another highway or ask for another letter. The last group remains open to longer extensions.</p>
<p><label for="parent16">Starting suffix </label><select id="parent16"><option value="181">181 letters</option><option value="180">180 letters</option></select></p>
<div class="sr-lengths"><button id="win16">Shortest success</button><button id="stop16">Competing highway</button><button id="clear16">Reset</button></div>
<code id="bits16"></code>
<div class="sr-lengths"><button id="left16">Add L</button><button id="right16">Add R</button><button id="undo16">Undo</button></div>
<div id="outcomes16" class="six-facts"></div><p id="decision16" role="status"></p>
<h3 id="competing">Why some continuations cannot work</h3>
<p>Once a competing highway repeats its departure counts along every future ray, later choices can become unreachable. Lean verifies a prefix for each of three competing periods. The proofs exclude the intended translation period at every later clock.</p>
<div class="six-links"><a href="{FINAL}/Block788.lean">788 blocks 1,132</a><a href="{FINAL}/Block844.lean">844 blocks 1,212</a><a href="{FINAL}/Block3912.lean">3,912 blocks 1,212</a><a href="{FINAL}/Shield.lean">General proof</a></div>
<div class="sr-scroll"><table><thead><tr><th>Plate by period</th><th>Path onset</th><th>Full reads</th><th>Proved from</th><th>Compare</th></tr></thead><tbody>{''.join(locked)}</tbody></table></div>
<p>The first two paths share the 20-edge drawing. The third follows a 44-edge drawing. <a href="{FINAL}/competing.csv">Exact spellings</a> · <a href="{FINAL}/Competing.lean">Literal rule proofs</a></p>
<p><a href="{FINAL}/t180d26out.csv">Other highways from 180</a> · <a href="{FINAL}/t181d27out.csv">Other highways from 181</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.51.0/PERIOD1052.md">Report and limits</a></p>
<h3 id="sixteen-records">Reference-sixteen records</h3>
<div class="six-groups">{''.join(details)}</div>
<script type="application/json" id="extensions16">{json.dumps([out,reports],separators=(',',':'))}</script>
</section>"""
