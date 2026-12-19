"""Interactive atlas of the period-1292 blank certificates."""
from period572 import ROOT,BASE,NEW,rows,pair,exceptional,evidence
import json,sys
TEN="data/family-24/period-732"
FINAL="data/family-24/period-1292"
def local(name):
    return rows('../period-1292/'+name+'.csv')

def study():
    lengths=local("lengths")
    n,p=17,1292
    fixed=local("fixed17")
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
        cut='second ' if i%224==0 and i else ''
        if i%16==0:buttons.append(f'<b class="{cut.strip()}">{d[0]}, {d[1]}</b>')
        status="two blank rules" if i in other else "proved from blank"
        cls=cut+("proved added" if i in other else "proved")
        buttons.append(f'<button type="button" class="{cls}" data-order="{i}" aria-label="Order {i}, {d}, {status}" title="{i} · {d} · {status}" aria-pressed="false">{d[2]}</button>')
        rec=dict(gates=[stage(d),stage(e)],cells=cells,turns=t+exceptional(n,e),first=len(t),d=d,e=e,cases=[])
        group=[r]+([other[i]]if i in other else [])
        for row in group:
            row['folder']=FINAL
            row['module']='Ref17x'+str(i).zfill(3)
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
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">24 edges</a> · <a href="period1212.html">Period 1,212</a></p>
<h1>Period 1,292 · All 1,456 orders from blank</h1>
<p>One drawing has 2,912 starting phases at reference seventeen. Each complementary pair gives a different cyclic walk. All 1,456 occur at <strong>every rule length from {max(int(q["earliest_contiguous"]) for q in lengths)}</strong>. Choose a cell to see its measured onset, rule and proof.</p>
<p><a href="#shared">One suffix, eight highways</a> · <a href="#exchange">Seven free letters</a> · <a href="#supply">Inlet counts</a> · <a href="#boundary">Compare schedules</a> · <a href="#carry1292">Add letters</a> · <a href="#table1292">All orders</a> · <a href="#files1292">Evidence</a></p>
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
{eight()}
<section class="sr-console" id="supply">
<h2>Where the walker enters</h2>
<p>These counts come from the selected blank trajectory before the final 183 moves of its approach. A westward step from V enters G. J lies immediately south of V.</p>
<div id="flow1292" class="six-facts"></div>
<p id="flow-note1292"></p>
<p><a href="{FINAL}/collar.csv">Exterior counts</a> · <a href="data/family-24/period-812/NorthSupply.lean">Northbound classification</a></p>
</section>
<section class="sr-console boundary-study" id="boundary" hidden>
<h2>Four schedules, one target</h2>
<p>Compare how many times the walker crosses F and G before reaching the same target. Each left-hand schedule starts with all protected cells empty. The two extra trips at either inlet leave the final counts unchanged.</p>
<label for="alternatives">Entries at F and G</label>
<select id="alternatives"><option value="00">16 and 16 · 193 trips</option><option value="10">18 and 16 · 195 trips</option><option value="01">16 and 18 · 195 trips</option><option value="11">18 and 18 · 197 trips</option></select>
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
<p>The diagrams count departures. Letters A to H mark the inlets. The dark ring marks the first cell of the most recent trip. A trip starts when the walker enters the region and finishes when it steps out. The orange line marks the last trip, with repeated circuits drawn over each other. Of the 1,456 recorded approaches, {sum(int(x['same_pairs'])for x in visits.values()):,} preserve the prescribed inlet and exit pairs and {sum(int(x['same_order'])for x in visits.values()):,} follow the exact inlet order. Only blank records supply measured return clocks. The seeded construction is available as a separate download.</p>
<div class="six-links"><a id="trip-json" download>Download both schedules</a> · <a href="{FINAL}/visits.csv">Primary observations</a> · <a href="{TEN}/returns.py">Seed compiler</a> · <a id="alternative-proof">Schedule proof</a> · <a href="{NEW}/Supply.lean">Sufficiency proof</a> · <a href="{NEW}/Lock.lean">Why late changes fail</a></div>
</section>
<section class="sr-console" id="carry{p}" hidden>
<h2>Choose the extra turns</h2>
<p id="prefix{p}"></p>
<label for="tail{p}">Free letters · enter any sequence of L and R</label>
<input id="tail{p}" type="text" value="LRRLLRLR" maxlength="2048" spellcheck="false" autocapitalize="characters">
<p id="report{p}" role="status"></p>
<code id="encoded{p}"></code>
<div class="six-links"><a id="download{p}" download>Download this rule</a> · <a href="{FINAL}/All1292.lean">All 1,456 orders</a></div>
</section>
<script type="application/json" id="data{p}">{json.dumps(data,separators=(',',':'))}</script>
<script defer src="period572.js"></script>

<h2 id="table1292">The 1,456 orders</h2>
<p>The smaller of 224<i>a</i> + 16<i>b</i> + <i>c</i> and its complement to 2,911 identifies the order. Each row links its primary plate and Lean certificate. The last column gives the start of the uninterrupted range of lengths that reproduce the recorded history. The calculation includes cyclic wraparound.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Period-1292 orders"><table><thead><tr><th>Order</th><th>First block</th><th>Second block</th><th>Moves</th><th>Path onset</th><th>Proved from</th><th>All lengths from</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
<h2 id="files1292">Plates and certificates</h2>
<p><a href="{FINAL}/orders.csv">Index</a> · <a href="{FINAL}/fixed17.csv">Blank records</a> · <a href="{FINAL}/lengths.csv">Lengths for each approach</a> · <a href="{FINAL}/kernel.txt">Kernel replay</a> · <a href="{FINAL}/All1292.lean">Combined proof</a></p>
<div class="six-groups">{''.join(details)}</div>"""

def eight():
    options=[]
    series=[]
    stats=[]
    trim={q["branch"]:q for q in local("written") if q['n']=='19'}
    for row in local('eighth'):
        k=row['source'][5:]
        kept=len((ROOT/FINAL/('p'+k+'n')).read_text().strip())-111
        tail=row['rule'][111:]
        cut=trim[k]['rule'][111:]
        for text,short in [(tail,False)]+([(cut,True)]if tail!=cut else []):
            label=k+(' wrapped'if short else '')
            options.append(f'<option>{label} · {len(text)} letters · order {row["order"]}</option>')
            series.append(dict(key=k,tail=text,cut=short,kept=kept,removed=len(tail)-len(text),order=row['order'],dx=row['dx'],dy=row['dy'],path=int(row['path'])))
        base=FINAL+'/Nineteen'+k
        depth=24 if k in ('C','Cx1') else 21
        tree='u'+k+'d'+str(depth)
        clocks=''.join(f'<td>{int(row[f]):,}</td>'for f in ('path','pose','full'))
        stats.append(f"""<tr><th scope="row"><a href="{base}/plate.png">{k}</a></th><td>{kept}</td><td>{len(tail)-kept}</td><td>{len(tail)}</td><td>{len(cut)}</td><td>{int(row['order']):,}</td>{clocks}<td><a href="{base}.lean">{int(row['time']):,}</a></td><td><a href="{FINAL}/Eight{k}.lean">All eight</a> · <a href="{base}/trace.csv">Trace</a> · <a href="{base}/window.csv">Window</a> · <a href="{FINAL}/{tree}.csv">Tree</a></td></tr>""")
    return f"""
<section class="sr-console" id="shared">
<h2>One suffix for eight highways</h2>
<p>All twelve <a href="period1212.html#shared">previous constructions</a> reach period 1,452 at reference nineteen. C keeps 252 letters and adds 77. Cx1 keeps 253 and adds 59. A gives the shortest selected suffix, 306 letters or 305 with a cyclic read.</p>
<div class="six-layout"><div>
<label for="branch1292">Choose a continuation</label>
<select id="branch1292">{''.join(options)}</select>
<p>Take six copies of L<sup>n−2</sup>RL and remove the last three letters. Add this suffix. Bold letters extend the previous construction.</p>
<code id="suffix1292"></code>
<label for="padding1292">Extra right turns, from 0 to 1,000</label>
<input type="number" step="1" min="0" max="1000" value="0" id="padding1292">
<p id="explain1292" role="status"></p>
<strong>Download rules by period</strong>
<div class="six-links" id="family1292"></div>
</div><div>
<a id="poster1292" href="{FINAL}/NineteenC/plate.png"><img id="preview1292" alt="Period 1,452, order 196" src="{FINAL}/NineteenC/plate.png"></a>
<p><a id="joint1292" href="{FINAL}/EightC.lean">Lean proof at all eight references</a> · <a href="{FINAL}/eighth.csv">Rule data</a> · <a href="{FINAL}/written.csv">Cyclic spellings</a></p>
<p>The unwrapped versions admit any number of extra right turns. A wrapped version reads its last left turns from the beginning of the word, so padding is disabled.</p>
</div></div>
<script type="application/json" id="options19">{json.dumps(series,separators=(',',':'))}</script>
<h3>Reference nineteen · period 1,452</h3>
<p>Choose a row label to open its plate. Path counts positions, pose adds heading and full also compares the colour read. Each proof starts at an aligned entrance. The clocks below are for unpadded, unwrapped words.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Twelve extensions to nineteen"><table><thead><tr><th>Plate</th><th>Kept</th><th>Added</th><th>Suffix</th><th>Written</th><th>Order</th><th>Path</th><th>Pose</th><th>Full</th><th>Proved from</th><th>Evidence</th></tr></thead><tbody>{''.join(stats)}</tbody></table></div>
<p>Complete trees exclude every unwrapped continuation through 24 new letters for C and Cx1, and through 21 for the other ten roots. These bounds concern the specified raw entrance. The positive lengths are upper bounds. All <a href="{FINAL}/competitors.csv">117 competing prefixes</a> at the deepest tested levels lead to the 21-turn family at period 1,012.</p>
</section>
{exchange()}"""

def exchange():
    records={q['id']:q for q in local('cube')}
    walks={(q['left'],q['right']):q for q in local('cube-walks')}
    ps=local('cube-pairs')
    # Store one common approach to the first unknown letter and raw words for the viewer.
    groups=[]
    for weight,last in [(3,1),(3,0),(2,0),(2,1)]:
        members={i:dict(ending=q['ending'],bits=q['bits'],module=q['module'])for i,q in records.items() if int(q['weight'])==weight and int(q['last'])==last}
        times={records[i]['time']for i in members}
        assert len(times)==1
        edges=[]
        for p in ps:
            i,j=p['left'],p['right']
            if i not in members or j not in members or p['failed']!='-1' or p['swaps']!='1':continue
            w=walks[i,j]
            edges.append([i,j,*[int(w[x])for x in ('start','length1','length2','rank','x','y','shared')]])
        assert len(edges)==(30 if weight==3 else 20)
        groups.append(dict(weight=weight,last=last,clock=int(times.pop()),members=members,edges=edges))
    strings=[]
    for q in sorted(records.values(),key=lambda q:int(q['id'])):
        m=FINAL+'/'+q['module']
        strings.append(f"""<tr><th scope="row"><code>{q['ending']}</code></th><td><code>{q['bits']} {q['last']}</code></td><td>{q['weight']}</td><td>{int(q['time']):,}</td><td><a href="{m}.lean">Proof</a> · <a href="{m}/plate.png">Plate</a> · <a href="{m}/trace.csv">Trace</a> · <a href="{m}/window.csv">Window</a></td></tr>""")
    summary=[]
    from collections import Counter
    for n in [16,17]:
        pairs=local(f'pairs{n}')
        classes=local(f'classes{n}')
        equal=sum(r['same']=='1'for r in pairs)
        observed=sum(r['failed']=='-1'and r['first']!='-1' for r in pairs)
        linked=sum(k*(k-1)//2 for k in Counter(r['sequence']for r in classes).values())
        summary.append(f'<tr><th scope="row">{n}</th><td><a href="{FINAL}/groups{n}.csv">{len(classes):,}</a></td><td><a href="{FINAL}/pairs{n}.csv">{len(pairs):,}</a></td><td>{equal:,}</td><td><a href="{FINAL}/walks{n}.csv">{observed:,}</a></td><td><a href="{FINAL}/classes{n}.csv">{linked:,}</a></td></tr>')
    payload=json.dumps(dict(stem=records['0']['rule'][:301],groups=groups),separators=(',',':'))
    return f"""
<section id="exchange" class="sr-console">
<h2>Seven free letters, one traversal</h2>
<p>Take a fixed 301-letter beginning and append any seven L or R choices. All 128 primitive words reach <a href="period1212.html#pick-1030">order 1,030 at reference sixteen</a>, with least period 1,212. There are 19 measured entrance clocks. Words with the same clock reach the same position and heading with identical departure counts everywhere. <a href="{FINAL}/SevenBits.lean">Lean proof for all 128</a></p>
<h3>Which endings exchange two walks?</h3>
<p>After each letter of the ending, write 1 if the number of Ls so far is odd, 0 if even. Keep the seventh bit fixed. In the four groups below, trading two adjacent unequal bits among the first six gives exactly the pairs related by one exchange. There are 100 such pairs in total. <a href="{FINAL}/ParityClass.lean">Lean proof of the four clocks</a>.</p>
<div id="switches" hidden>
<label for="class19">Choose a group by its entrance clock</label>
<select id="class19">{''.join(f'<option>{g["clock"]:,} moves · {len(g["members"])} endings</option>'for g in groups)}</select>
<p id="group19"></p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Adjacent exchanges"><svg viewBox="0 0 960 220" id="graph19" role="group" aria-label="Exchange graph"></svg></div>
<p>Each box shows six parity bits. Each line joins two rules with a single exchange. Choose a box to inspect one of its links or use the pair selector.</p>
<label for="edge19">Inspect a pair</label>
<select id="edge19"></select>
<p id="comparison19" role="status"></p>
<div class="six-layout" id="routes19"></div>
<label for="clock19" id="elapsed19"></label>
<input id="clock19" type="range" min="0" value="0">
<div class="sr-lengths"><button id="begin19">Start</button><button id="back19">−1</button><button id="add19">+1</button><button id="finish19">Reunion</button></div>
<p>Teal and orange mark the two walks. The dark point marks the shared starting cell. A triangle shows the heading. Both views use the original blank-start coordinates.</p>
</div>
<script type="application/json" id="swaps19">{payload}</script>
<p><strong>The boundary matters.</strong> The endings <code>LLLRLLL</code> and <code>LLLRRLR</code> give <code>101101 0</code> and <code>101110 0</code>. They exchange adjacent bits, yet they enter at 161,200 and 161,232. The four groups above describe 70 of the 128 endings.</p>
<p>The <a href="{FINAL}/Hub.lean">local turn theorem</a> applies to two walks that each return to the starting cell for the first time. Once the interiors can trade places and the first directions differ, the exits agree exactly when one of the next two letters also changes. <a href="period1212.html#exchange">General criterion</a> · <a href="{FINAL}/cube.csv">All endings</a> · <a href="{FINAL}/cube-pairs.csv">Pair tests</a> · <a href="{FINAL}/cube-walks.csv">Walks</a></p>
<details><summary>Each ending, entrance and proof</summary><div class="sr-scroll"><table><thead><tr><th>Ending</th><th>Parity</th><th>Ones in first six</th><th>Entrance</th><th>Evidence</th></tr></thead><tbody>{''.join(strings)}</tbody></table></div></details>
<h3>How often does this explain a common entrance?</h3>
<p>We grouped distinct sampled rules by aligned time, split, position and heading. We then tested the entire raw tape. The last two columns count pairs explained by consecutive first-return exchanges, then all pairs connected by a chain through other observed rules. Earlier differences that could not be matched stop the direct comparison. These are sample counts.</p>
<div class="sr-scroll"><table><thead><tr><th>Reference</th><th>Rules in groups</th><th>Pairs</th><th>Equal tape</th><th>Direct sequence</th><th>Connected</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
</section>"""
