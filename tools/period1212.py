"""Interactive atlas of the period-1212 blank certificates."""
from period572 import ROOT,BASE,NEW,rows,pair,exceptional,evidence
import json,sys
TEN="data/family-24/period-732"
FINAL="data/family-24/period-1212"
def local(name):
    return rows('../period-1212/'+name+'.csv')

def study():
    lengths=local("lengths")
    n,p=16,1212
    fixed=local("fixed16")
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
        cut='second ' if i%195==0 and i else ''
        if i%15==0:buttons.append(f'<b class="{cut.strip()}">{d[0]}, {d[1]}</b>')
        status="two blank rules" if i in other else "proved from blank"
        cls=cut+("proved added" if i in other else "proved")
        buttons.append(f'<button type="button" class="{cls}" data-order="{i}" aria-label="Order {i}, {d}, {status}" title="{i} · {d} · {status}" aria-pressed="false">{d[2]}</button>')
        rec=dict(gates=[stage(d),stage(e)],cells=cells,turns=t+exceptional(n,e),first=len(t),d=d,e=e,cases=[])
        group=[r]+([other[i]]if i in other else [])
        for row in group:
            row['folder']=FINAL
            row['module']='Ref16x'+str(i).zfill(3)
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
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">24 edges</a> · <a href="period1132.html">Period 1,132</a></p>
<h1>Period 1,212 · All 1,170 orders from blank</h1>
<p><a href="period1292.html#shared">All twelve suffixes now extend through nineteen.</a> · <a href="period1292.html#exchange">128 blank rules for order 1,030</a></p>
<p>One drawing has 2,340 starting phases at reference sixteen. Each complementary pair gives a different cyclic walk. All 1,170 occur at <strong>every rule length from {max(int(q["earliest_contiguous"]) for q in lengths)}</strong>. Choose a cell to see its measured onset, rule and proof.</p>
<p><a href="#shared">One suffix, seven highways</a> · <a href="#minimum">Minimum for A</a> · <a href="#exchange">Excursion exchange</a> · <a href="#supply">Inlet counts</a> · <a href="#boundary">Compare schedules</a> · <a href="#carry1212">Add letters</a> · <a href="#table1212">All orders</a> · <a href="#files1212">Evidence</a></p>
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
{eighteen()}
<section class="sr-console" id="supply">
<h2>Where the walker enters</h2>
<p>These counts come from the selected blank trajectory before the final 171 moves of its approach. A westward step from V enters G. J lies immediately south of V.</p>
<div id="flow1212" class="six-facts"></div>
<p id="flow-note1212"></p>
<p><a href="{FINAL}/collar.csv">Exterior counts</a> · <a href="data/family-24/period-812/NorthSupply.lean">Northbound classification</a></p>
</section>
<section class="sr-console boundary-study" id="boundary" hidden>
<h2>Four schedules, one target</h2>
<p>Compare how many times the walker crosses F and G before reaching the same target. Each left-hand schedule starts with all protected cells empty. The two extra trips at either inlet leave the final counts unchanged.</p>
<label for="alternatives">Entries at F and G</label>
<select id="alternatives"><option value="00">15 and 15 · 181 trips</option><option value="10">17 and 15 · 183 trips</option><option value="01">15 and 17 · 183 trips</option><option value="11">17 and 17 · 185 trips</option></select>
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
<p>The diagrams count departures. Letters A to H mark the inlets. The dark ring marks the first cell of the most recent trip. A trip starts when the walker enters the region and finishes when it steps out. The orange line marks the last trip, with repeated circuits drawn over each other. All 1,170 observed histories make 181 trips. Of these, 1,107 preserve the prescribed inlet and exit pairs and 718 follow the exact inlet order. Only blank records supply measured return clocks. The seeded construction is available as a separate download.</p>
<div class="six-links"><a id="trip-json" download>Download both schedules</a> · <a href="{FINAL}/visits.csv">Primary observations</a> · <a href="{TEN}/returns.py">Seed compiler</a> · <a id="alternative-proof">Schedule proof</a> · <a href="{NEW}/Supply.lean">Sufficiency proof</a> · <a href="{NEW}/Lock.lean">Why late changes fail</a></div>
</section>
<section class="sr-console" id="carry{p}" hidden>
<h2>Choose the extra turns</h2>
<p id="prefix{p}"></p>
<label for="tail{p}">Free letters · enter any sequence of L and R</label>
<input id="tail{p}" type="text" value="LRRLLRLR" maxlength="2048" spellcheck="false" autocapitalize="characters">
<p id="report{p}" role="status"></p>
<code id="encoded{p}"></code>
<div class="six-links"><a id="download{p}" download>Download this rule</a> · <a href="{FINAL}/All1212.lean">All 1,170 orders</a></div>
</section>
<script type="application/json" id="data{p}">{json.dumps(data,separators=(',',':'))}</script>
<script defer src="period572.js"></script>

<h2 id="table1212">The 1,170 orders</h2>
<p>The smaller of 195<i>a</i> + 15<i>b</i> + <i>c</i> and its complement to 2,339 identifies the order. Each row links its primary plate and Lean certificate. The last column gives the start of the uninterrupted range of lengths that reproduce the recorded history. The calculation includes cyclic wraparound.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Period-1212 orders"><table><thead><tr><th>Order</th><th>First block</th><th>Second block</th><th>Moves</th><th>Path onset</th><th>Proved from</th><th>All lengths from</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
<h2 id="files1212">Plates and certificates</h2>
<p><a href="{FINAL}/orders.csv">Index</a> · <a href="{FINAL}/fixed16.csv">Blank records</a> · <a href="{FINAL}/lengths.csv">Lengths for each approach</a> · <a href="{FINAL}/kernel.txt">Kernel replay</a> · <a href="{FINAL}/All1212.lean">Combined proof</a></p>
<div class="six-groups">{''.join(details)}</div>"""

def eighteen():
    records=local('seventh')
    short={r['branch']:r for r in local('written') if r['n']=='18'}
    family=[]
    options=[]
    stats=[]
    for r in records:
        key=r['source'][5:]
        p=key.split('x')[0]
        kept=232 if p!='A' else 240
        if p.startswith('Min'):
            kept=len(next(q['rule'] for q in local('minimum')if q['source'][5:]==p))-99
        tail=r['rule'][105:]
        path=FINAL+'/Next'+key
        def add(name,letters,cut=False):
            options.append(f'<option value="{name}">{name} · {kept} + {len(letters)-kept} · order {r["order"]}</option>')
            family.append(dict(key=name,tail=letters,cut=cut,kept=kept,order=r['order'],dx=r['dx'],dy=r['dy'],path=int(r['path'])))
        add(key,tail)
        if key=='Cx1':add('Cx1 wrapped',short[key]['rule'][105:],True)
        stats.append(f"""<tr><th scope="row"><a href="{path}/plate.png">{key}</a></th><td>{kept}</td><td>{len(tail)-kept}</td><td>{len(tail)}</td><td>{r['order']}</td><td>{int(r['path']):,}</td><td>{int(r['pose']):,}</td><td>{int(r['full']):,}</td><td><a href="{path}.lean">{int(r['time']):,}</a></td><td><a href="{path}/trace.csv">Trace</a> · <a href="{path}/window.csv">Window</a> · <a href="{FINAL}/Seven{key}.lean">Proof</a></td></tr>""")
    trees=[]
    for key in ['C','B1','C1','C2','C3','C4','C5','A','Min1','Min2','Min3']:
        name='u'+key+'d21'
        wins=local(name+'success')
        locks=local(name+'out')
        y=sum(2**(21-len(r['added']))for r in wins)
        z=sum(2**(21-len(r['added']))for r in locks)
        trees.append(f'<tr><th scope="row"><a href="{FINAL}/{name}.csv">{key}</a></th><td><a href="{FINAL}/{name}success.csv">{y:,}</a></td><td>{z:,}</td><td>{2**21-y-z:,}</td><td><a href="{FINAL}/{name}out.csv">{len(locks):,}</a></td></tr>')
    return f"""
<section class="sr-console" id="shared">
<h2>One suffix for seven highways</h2>
<p>The seven shortest unwrapped suffixes through seventeen each have 232 letters. All seven reach period 1,372 at reference eighteen after further choices. C needs only 20 more. The earlier 240-letter A and all three new 235-letter A suffixes also extend. The new ones work with 33, 47 and 71 extra choices respectively. Each needs at least 22.</p>
<div class="six-layout"><div>
<label for="branch1212">Choose a continuation</label>
<select id="branch1212">{''.join(options)}</select>
<p>Bold letters extend the retained suffix. The reference prefix consists of six copies of L<sup>n−2</sup>RL with the last three letters removed.</p>
<code id="suffix1212"></code>
<label for="padding1212">Extra right turns, from 0 to 1,000</label>
<input type="number" step="1" min="0" max="1000" value="0" id="padding1212">
<p id="explain1212" role="status"></p>
<strong>Download rules by period</strong>
<div class="six-links" id="family1212"></div>
</div><div>
<a id="poster1212" href="{FINAL}/NextC/plate.png"><img id="preview1212" alt="Period 1,372, order 953" src="{FINAL}/NextC/plate.png"></a>
<p><a id="joint1212" href="{FINAL}/SevenC.lean">Lean proof at all seven references</a> · <a href="{FINAL}/seventh.csv">Rule data</a></p>
<p>For a shorter spelling choose <strong>Cx1 wrapped</strong>. The full suffix ends in four left turns, available again at the start of all seven words. This gives 249 written suffix letters and a 354-letter rule at eighteen. Use an unwrapped option for arbitrary padding.</p>
</div></div>
<script type="application/json" id="options18">{json.dumps(family,separators=(',',':'))}</script>
<h3>Reference eighteen · period 1,372</h3>
<p>Each label opens a plate. The clocks give the first repeating position, then position with heading, then position with heading and colour read. The proof starts at an aligned block entrance.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Highways at eighteen"><table><thead><tr><th>Plate</th><th>Kept</th><th>Added</th><th>Suffix</th><th>Order</th><th>Path</th><th>Pose</th><th>Full</th><th>Proved from</th><th>Evidence</th></tr></thead><tbody>{''.join(stats)}</tbody></table></div>
<h3>How short can an extension be?</h3>
<p>Of the seven 232-letter roots, C is the only one to reach the target within 21 new letters. The 20-letter success accounts for two complete strings. A separate 21-letter success accounts for a third. Every other root needs more choices. The bounds apply to this unwrapped entrance test.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Complete 21-letter continuation trees"><table><thead><tr><th>Root</th><th>Period 1,372</th><th>Period 956</th><th>Needs another letter</th><th>Competing prefixes</th></tr></thead><tbody>{''.join(trees)}</tbody></table></div>
<p>All <a href="{FINAL}/competitors.csv">{len(local("competitors"))} competing prefixes</a> match the 21-right-turn family at period 956. In {sum(r["front"]=="0" for r in local("competitors"))} cases the complete protected region agrees only at the next block start. See <a href="period1132.html#competing">why the competing period persists</a>.</p>
</section>
{minimumA()}
<section class="sr-console" id="exchange">
<h2>When can two closed walks trade places?</h2>
<p>They can share cells. At each visit away from the starting turn, check whether changing the number of earlier departures would change the turn. Moving a walk later adds the visits of the other walk at that cell. Moving it earlier subtracts them.</p>
<p>The <a href="{FINAL}/Exchange.lean">Lean criterion</a> checks both initial directions and exactly those intervals of turn letters. These conditions are necessary and sufficient to trace both specified excursions in the opposite order. The ant rejoins the same path for the next step if the new exit turn points in the original outgoing direction. At that point all raw departure counts agree.</p>
<h3>Example · the 8- and 648-move excursions</h3>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Letters at shared cells"><table><thead><tr><th>Cell</th><th>Earlier departure counts</th><th>Short first · C1</th><th>Long first · C3</th></tr></thead><tbody>
<tr><th scope="row">(3, −8)</th><td>324, 325, 326</td><td>LRR</td><td>RRL</td></tr>
<tr><th scope="row">(3, −9)</th><td>264, 265, 266</td><td>LLL</td><td>LLL</td></tr>
<tr><th scope="row">(4, −10)</th><td>241, 242</td><td>LL</td><td>LL</td></tr>
</tbody></table></div>
<p>Both rules leave the shared cell to the south after the final turn. At move 276,742 the head is at (3, −9) and the departure counts on the whole grid agree. The words can still differ at later reads.</p>
<p><a href="period1132.html#exchange17">Step through both routes</a> · <a href="{FINAL}/TwoWalks.lean">Application of the theorem</a> · <a href="data/family-24/period-1132/exchange.csv">All 658 observations</a></p>
</section>"""

def minimumA():
    a=local('minimum')
    k=len(a[0]['rule'])-304
    links=[]
    for r in a:
        label=r['source'][5:]
        name=FINAL+'/Next'+label
        links.append(f"""<tr><th scope="row"><a href="{name}/plate.png">{label}</a></th><td><code>{r['rule'][304:]}</code></td><td>{r['order']}</td><td>{int(r['path']):,}</td><td>{int(r['full']):,}</td><td><a href="{name}.lean">{int(r['time']):,}</a></td><td><a href="{FINAL}/Six{label}.lean">Six references</a> · <a href="{name}/trace.csv">Trace</a> · <a href="{name}/window.csv">Window</a></td></tr>""")
    return f"""<section class="sr-console" id="minimum">
<h2>The minimum for A at seventeen</h2>
<p>The earlier <a href="period1132.html#shared">A construction</a> kept 205 choices and added 35. The minimum is <strong>{k} added choices</strong>, giving a shared suffix of {205+k} letters. This is the shortest way to reach the specified entrance while retaining the whole 205-letter prefix and reading without wraparound.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Shortest continuations of A"><table><thead><tr><th>Plate</th><th>Added letters</th><th>Order</th><th>Path</th><th>Full</th><th>Proof starts</th><th>Evidence</th></tr></thead><tbody>{''.join(links)}</tbody></table></div>
<p>A repeated window alone can be misleading. At depth 29 two apparent period-108 repeats failed just one and four moves past the cutoff. The forward check rejected both and the search continued. <a href="{FINAL}/transients.csv">See the first contradictions</a>.</p>
<p><a href="{FINAL}/minimum.csv">Minimum witnesses</a> · <a href="{FINAL}/tAd{k}.csv">Complete tree</a> · <a href="{FINAL}/tAd{k}success.csv">Successful prefixes</a> · <a href="{FINAL}/tAd{k}out.csv">Competing prefixes</a></p>
</section>"""
