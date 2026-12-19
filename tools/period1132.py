"""Interactive atlas of the period-1132 blank certificates."""
from period572 import ROOT,BASE,NEW,rows,pair,exceptional,evidence
import json,sys
TEN="data/family-24/period-732"
FINAL="data/family-24/period-1132"
def local(name):
    return rows('../period-1132/'+name+'.csv')

def study():
    lengths=local("lengths")
    n,p=15,1132
    fixed=local("fixed15")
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
        cut='second ' if i%168==0 and i else ''
        if i%14==0:buttons.append(f'<b class="{cut.strip()}">{d[0]}, {d[1]}</b>')
        status="two blank rules" if i in other else "proved from blank"
        cls=cut+("proved added" if i in other else "proved")
        buttons.append(f'<button type="button" class="{cls}" data-order="{i}" aria-label="Order {i}, {d}, {status}" title="{i} · {d} · {status}" aria-pressed="false">{d[2]}</button>')
        rec=dict(gates=[stage(d),stage(e)],cells=cells,turns=t+exceptional(n,e),first=len(t),d=d,e=e,cases=[])
        group=[r]+([other[i]]if i in other else [])
        for row in group:
            row['folder']=FINAL
            row['module']='Ref15x'+str(i).zfill(3)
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
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">24 edges</a> · <a href="period1052.html">Period 1,052</a></p>
<h1>Period 1,132 · All 924 orders from blank</h1>
<p><a href="period1212.html#shared">All seven shortest suffixes extend through reference eighteen.</a> · <a href="period1212.html#minimum">The minimum for A</a> · <a href="period1212.html#exchange">General exchange theorem</a></p>
<p>One drawing has 1,848 starting phases at reference fifteen. Each pair gives a different cyclic walk. All 924 occur at <strong>every rule length from {max(int(q["earliest_contiguous"]) for q in lengths)}</strong>. Choose a cell to see its measured onset, rule and proof.</p>
<p><a href="#shared">One suffix, six highways</a> · <a href="#competing">Competing periods</a> · <a href="#supply">Inlet counts</a> · <a href="#boundary">Compare schedules</a> · <a href="#carry1132">Add letters</a> · <a href="#table1132">All orders</a> · <a href="#files1132">Evidence</a></p>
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
{seventeen()}
<section class="sr-console" id="supply">
<h2>Where the walker enters</h2>
<p>These counts come from the selected blank trajectory before the final 159 moves of its approach. A westward step from V enters G. J lies immediately south of V.</p>
<div id="flow1132" class="six-facts"></div>
<p id="flow-note1132"></p>
<p><a href="{FINAL}/collar.csv">Exterior counts</a> · <a href="data/family-24/period-812/NorthSupply.lean">Northbound classification</a></p>
</section>
<section class="sr-console boundary-study" id="boundary" hidden>
<h2>Four schedules, one target</h2>
<p>Compare how many times the walker crosses F and G before reaching the same target. Each left-hand schedule starts with all protected cells empty. The two extra trips at either inlet leave the final counts unchanged.</p>
<label for="alternatives">Entries at F and G</label>
<select id="alternatives"><option value="00">14 and 14 · 169 trips</option><option value="10">16 and 14 · 171 trips</option><option value="01">14 and 16 · 171 trips</option><option value="11">16 and 16 · 173 trips</option></select>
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
<div class="six-links"><a id="download{p}" download>Download this rule</a> · <a href="{FINAL}/All1132.lean">All 924 orders</a></div>
</section>
<script type="application/json" id="data{p}">{json.dumps(data,separators=(',',':'))}</script>
<script defer src="period572.js"></script>

<h2 id="table1132">The 924 orders</h2>
<p>The smaller of 168<i>a</i> + 14<i>b</i> + <i>c</i> and its complement to 1,847 identifies the order. Each row links its primary plate and Lean certificate. The last column gives the start of the uninterrupted range of lengths that reproduce the recorded history. The calculation includes cyclic wraparound.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Period-1132 orders"><table><thead><tr><th>Order</th><th>First block</th><th>Second block</th><th>Moves</th><th>Path onset</th><th>Proved from</th><th>All lengths from</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
<h2 id="files1132">Plates and certificates</h2>
<p><a href="{FINAL}/orders.csv">Index</a> · <a href="{FINAL}/fixed15.csv">Blank records</a> · <a href="{FINAL}/lengths.csv">Lengths for each approach</a> · <a href="{FINAL}/kernel.txt">Kernel replay</a> · <a href="{FINAL}/All1132.lean">Combined proof</a></p>
<div class="six-groups">{''.join(details)}</div>"""

def seventeen():
    records=local('sixth')+local('extra')
    roots={p:records[i]['rule'][:304+(p!='A')] for i,p in enumerate('ABC')}
    trees={}
    branch=[]
    sets=[]
    options=[]
    cases=[]
    for r in records:
        key=r['source'][5:];p=key[0]
        ext=r['rule'][len(roots[p]):]
        lab=f"{key} · {len(roots[p])-99} + {len(ext)} letters · order {r['order']}"
        if key=='B':lab+=' (sample)'
        if key=='B1':lab+=' (minimum)'
        options.append(f'<option value="{key}">{lab}</option>')
        path=FINAL+'/Extend'+key
        ident=f'<a href="{path}/plate.png">{key}</a>'
        branch.append(f"""<tr><th scope="row">{ident}</th><td>{len(roots[p])-99}</td><td>{len(ext)}</td><td>{len(r['rule'])-99}</td><td>{r['order']}</td><td>{int(r['path']):,}</td><td>{int(r['pose']):,}</td><td>{int(r['full']):,}</td><td><a href="{path}.lean">{int(r['time']):,}</a></td><td><a href="{path}/trace.csv">Trace</a> · <a href="{path}/window.csv">Window</a> · <a href="{FINAL}/Six{key}.lean">Proof</a></td></tr>""")
        cases.append(dict(key=key,kept=len(roots[p])-99,tail=r['rule'][99:],dx=r['dx'],dy=r['dy'],order=r['order'],path=int(r['path']),t=int(r['time'])))
    exchange=local('exchange')
    log=[[[int(q[t+j]) for t in ('x','y','h','rank')]+[q['turn'+j]] for q in exchange] for j in ('1','3')]
    total=0
    for p in 'ABC':
        base='t'+p+'d26'
        wins=local(base+'success')
        locks=local(base+'out')
        seen=sum(2**(26-len(q['added'])) for q in wins)
        mass=sum(2**(26-len(q['added'])) for q in locks)
        ends=[(r['added'],1292) for r in wins]+[(r['added'],int(r['period'])) for r in locks]
        trees[p]=(26,ends,wins[0]['added'] if wins else '',min((r['added'] for r in locks),key=len,default=''))
        sets.append(f'<tr><th scope="row"><a href="{FINAL}/{base}.csv">{p}</a></th><td><a href="{FINAL}/{base}success.csv">{seen:,}</a></td><td>{mass:,}</td><td>{2**26-mass-seen:,}</td><td><a href="{FINAL}/{base}out.csv">{len(locks):,}</a></td></tr>')
        total+=len(locks)
    short=[]
    for row in local('cuts'):
        name=row['branch']
        if row['n']!='17' or name not in ('A','B1','C3'):continue
        tail=row['rule'][99:]
        links=[]
        for n in range(12,18):
            w=(('L'*(n-2)+'RL')*6)[:-3]+tail
            links.append(f'<a download="cut-{name}-{n}.txt" href="data:text/plain;charset=utf-8,{w}%0A">{80*n-68:,}</a>')
        short.append(f"""<tr><th scope="row"><a href="{FINAL}/Cut{name}.lean">{name}</a></th><td>{row['removed']}</td><td>{len(tail)}</td><td>{len(row['rule'])}</td><td>{' · '.join(links)}</td></tr>""")
    prior='data/family-24/period-1052'
    count=len(local('entrances'))
    return f"""
<section class="sr-console" id="shared">
<h2>One suffix for six highways</h2>
<p>Start with six copies of L<sup>n−2</sup>RL and remove the final three letters. Append one shared suffix. Each choice below preserves all 205 or 206 letters of a <a href="period1052.html#shared">shortest construction through sixteen</a>. The added letters are in bold. The same suffix works for all six reference lengths, even after appending any number of right turns.</p>
<div class="six-layout">
<div>
<label for="branch1132">Select a continuation</label>
<select id="branch1132">{''.join(options)}</select>
<code id="suffix1132"></code>
<label for="padding1132">Extra right turns, from 0 to 1,000</label>
<input type="number" step="1" min="0" max="1000" value="0" id="padding1132">
<p id="explain1132" role="status"></p>
<strong>Download rules by period</strong>
<div class="six-links" id="family1132"></div>
</div>
<div>
<a id="poster1132" href="{FINAL}/ExtendA/plate.png"><img id="preview1132" loading="eager" alt="Period 1,292, branch A" src="{FINAL}/ExtendA/plate.png"></a>
<p><a id="joint1132" href="{FINAL}/SixA.lean">Lean proof for all six lengths</a> · <a href="{FINAL}/sixth.csv">Three branches</a> · <a href="{FINAL}/extra.csv">Further continuations</a></p>
</div></div>
<script type="application/json" id="choices17">{json.dumps(cases,separators=(',',':'))}</script>
<h3>Reference seventeen · period 1,292</h3>
<p>Each branch label opens its unpadded plate. The path, pose and full columns give the first repeating position, position with heading, and position with heading and read colour. The proof starts at an aligned block entrance.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Reference seventeen"><table><thead><tr><th>Plate</th><th>Kept</th><th>Added</th><th>Suffix</th><th>Order</th><th>Path</th><th>Pose</th><th>Full</th><th>Proof starts</th><th>Evidence</th></tr></thead><tbody>{''.join(branch)}</tbody></table></div>
<h3 id="exchange17">Two routes meet again</h3>
<p>Compare C1 with C3. At move 276,085 they read letter 325 on the same cell. C1 turns left and C3 turns right. They trace the same two closed walks in opposite orders. The short walk takes 8 moves and the long one takes 648. After one more step, even the departure counts on the entire grid agree. C2 and C4 do the same.</p>
<script id="moves17" type="application/json">{json.dumps(log,separators=(',',':'))}</script>
<div class="compare17">
<div><strong>C1 · short walk first</strong><svg id="view17-0" viewBox="0 0 180 300" role="img"></svg><span id="here17-0"></span></div>
<div><strong>C3 · long walk first</strong><svg id="view17-1" viewBox="0 0 180 300" role="img"></svg><span id="here17-1"></span></div>
</div>
<label for="instant17" id="clock17">Physical clock</label>
<input type="range" id="instant17" min="0" max="657" value="8">
<div class="sr-lengths"><button data-meet="0">First choice</button><button data-meet="8">8 moves</button><button data-meet="648">648 moves</button><button data-meet="656">Final turn</button><button data-meet="657">Reunion</button></div>
<p><a href="{FINAL}/Swap.lean">Lean proof of reunion at 276,742</a> · <a href="{FINAL}/exchange.csv">Step comparison</a> · <a href="{FINAL}/excursions17.py">Check the two excursions</a></p>
<h3>Write fewer letters by wrapping</h3>
<p>The last five choices of C3 are all left turns. Each rule begins with those same five turns. Writing only 227 suffix letters and letting the rule wrap gives the same entrance at all six lengths. A and B1 each save one letter. These shorter versions work as written. Use the full suffix above when adding extra turns.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Cyclic reductions"><table id="cuts17"><thead><tr><th>Proof</th><th>Saved</th><th>Written suffix</th><th>Length at 17</th><th>Download by period</th></tr></thead><tbody>{''.join(short)}</tbody></table></div>
<p><a href="{FINAL}/cuts.csv">Shortest written words that reproduce each recorded prefix</a></p>
<h3>Which branches need the fewest extra letters?</h3>
<p>C needs exactly 26. Six continuations work, two for order 79 and four for order 95. B also needs exactly 26. The original A bounds were 27 to 35. <a href="period1212.html#minimum">The deeper search gives exactly 30.</a> These bounds concern the retained prefixes and the specified unwrapped entrance. They leave open other entrances and shorter cyclic spellings.</p>
<p>The table counts all 67,108,864 strings of 26 letters per branch. When an earlier prefix already forces a highway, it accounts for every possible ending below it. The last column counts each such competing prefix once.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="All continuations at depth 26"><table><thead><tr><th>Branch</th><th>Period 1,292</th><th>Period 900</th><th>Needs another letter</th><th>Competing prefixes</th></tr></thead><tbody>{''.join(sets)}</tbody></table></div>
<h3>Follow a prefix</h3>
<p>Choose a starting suffix, then add letters or jump to an example. The counts below include every way of filling the unused positions up to 26.</p>
<label for="parent17">Starting suffix</label>
<select id="parent17"><option value="C">C · 206 letters</option><option value="B">B · 206 letters</option><option value="A">A · 205 letters</option></select>
<div class="sr-lengths"><button id="win17">Shortest success</button><button id="stop17">Competing highway</button><button id="clear17">Reset</button></div>
<code id="bits17"></code>
<div class="sr-lengths"><button id="left17">Add L</button><button id="right17">Add R</button><button id="undo17">Undo</button></div>
<div id="outcomes17" class="six-facts"></div><p id="decision17" role="status"></p>
<script type="application/json" id="trees17">{json.dumps(trees,separators=(',',':'))}</script>
</section>
<section class="sr-console" id="competing">
<h2>Why the other highway wins</h2>
<p>All {total:,} competing prefixes here produce the same drawing as the earlier periods 788 and 844. Each block has 21 right turns. With reference length <i>n</i>, the busiest cells receive exactly 4<i>n</i> departures. The target drawing has 29 right turns per block and needs 6<i>n</i> − 3 letters. Both drawings can therefore use the same start of the rule.</p>
<p>After the 21-turn entrance, the least period is 56<i>n</i> − 52, or half that for a balanced split. To repeat after 80<i>n</i> − 68 moves, the ant would need an integer displacement strictly between two and three in absolute value on each axis. No extension can do that.</p>
<div class="six-links"><a href="{FINAL}/Twenty.lean">4n departures</a> · <a href="{FINAL}/Lift21.lean">Entrance theorem</a> · <a href="{FINAL}/Separation.lean">Period exclusion</a> · <a href="{FINAL}/entrances.csv">{count:,} prefix replays</a></div>
<p>The replay checks the earlier counts across the whole protected region at both block starts. Lean verifies the general result and one blank example per length. The four period-3,912 exceptions from <a href="period1052.html#competing">reference sixteen</a> remain separate.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Three verified competing prefixes"><table><thead><tr><th>Reference</th><th>Plate</th><th>Letters</th><th>Full onset</th><th>Aligned entrance</th><th>Split</th><th>Excluded period</th></tr></thead><tbody>
{''.join(f"""<tr><th scope="row">{q['n']}</th><td><a href="{FINAL+'/Rival900' if q['period']=='900' else prior+'/Block'+q['period']}/plate.png">{q['period']}</a></td><td>{len(q['rule'])}</td><td>{int(q['full']):,}</td><td><a href="{FINAL}/Rival{q['period']}.lean">{int(q['T']):,}</a></td><td>({q['a']}, {q['b']}, {q['c']})</td><td>{80*int(q['n'])-68:,}</td></tr>""" for q in local('rivals'))}
</tbody></table></div>
<p><a href="{FINAL}/rivals.csv">Three verified prefixes</a> · <a href="{FINAL}/Rival900/trace.csv">Period 900 trace</a> · <a href="{FINAL}/Rival900/window.csv">Onset window</a></p>
</section>"""
