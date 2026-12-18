"""Build the index of complete set of blank and seeded period-732 orders."""
from period572 import ROOT,BASE,NEW,rows,pair,exceptional,evidence,stem
import json,sys
TEN="data/family-24/period-732"

FINAL="data/family-24/central-732"

def study():
    fresh={int(q["order"]) for q in rows("../central-732/witnesses.csv")}
    lengths=rows("../central-732/lengths.csv")
    n,p=10,732
    fixed={int(r['order']):r for r in rows('../central-732/fixed10.csv')}
    total=len(fixed)
    caps={int(r['order']):r for r in rows('../central-732/bounds.csv')}
    visits={q['rule']:q for q in rows("../period-732/visits.csv")+rows("../central-732/visits.csv")}
    sys.path.insert(0,str(ROOT/TEN))
    import returns
    approach=returns.approach
    plans=returns.programs()
    by={}
    for entry in rows("../period-732/gates.csv")+rows("../central-732/gates.csv"):by.setdefault(entry['rule'],[]).append(entry)
    cells={r["x"]+","+r["y"]:r["variable"] for r in rows("field.csv") if r["variable"]}
    def stage(d):
        start,turns=approach.last(n,d)
        field={f"{x},{y}":v for (x,y),v in approach.earlier(n,d).items()}
        return dict(start=start,turns=turns,fields=field)
    mx=max(int(r['B']) for r in caps.values())
    buttons=['<b>a, b</b>']+[f"<b>{v}</b>" for v in range(n-1)]
    details=[]
    summary=[]
    data=[]
    for i in range(189):
        d,e=pair(n,i)
        t=exceptional(n,d)
        cut='second ' if i in (63,126) else ''
        if i%9==0:buttons.append(f'<b class="{cut.strip()}">{d[0]}, {d[1]}</b>')
        status="proved from blank in v1.47.0" if i in fresh else "proved from blank"
        cls=cut+("proved added" if i in fresh else "proved")
        buttons.append(f'<button type="button" class="{cls}" data-order="{i}" aria-label="Order {i}, {d}, {status}" title="{i} · {d} · {status}" aria-pressed="false">{d[2]}</button>')
        rec=dict(gates=[stage(d),stage(e)],cells=cells,turns=t+exceptional(n,e),first=len(t),d=d,e=e,cases=[])
        split=e if d[2]==8 else d
        head=f'<tr data-line="{i}"><th scope="row"><a href="#pick-{i}">{i}</a></th><td>{d}</td><td>{e}</td><td>{len(t)} + {p-len(t)}</td>'
        if i in fixed:
            r=fixed[i]
            cap=caps[i]
            r['folder']=FINAL if i in fresh else TEN
            q={k:r[k] for k in ('rule','a','b','c','dx','dy','path','pose','full','time','folder')}
            q["gates"]=by[r["rule"]]
            z=visits[r["rule"]]
            split=tuple(int(z[k]) for k in "abc")
            q["visits"]=dict(observed=z["observed"],proposed=z["proposed"],clocks=list(map(int,z["clocks"].split())),
                samePairs=bool(int(z["same_pairs"])),split=split)
            rec.update(shortest=int(lengths[i]['shortest']),fromLength=int(lengths[i]['earliest_contiguous']),fresh=i in fresh)
            rec.update(lower=cap['B'],length=mx,carry=cap['rule'],entry=cap['time'],cases=[q])
            path=r["folder"]+"/"+stem(r)
            limit=f'<a href="{r["folder"]}/Bound{i:02}.lean">{cap["B"]}</a>' if i!=75 else f'<a href="{FINAL}/Direct10.lean">173</a>'
            summary.append(head+f"""<td><a href="{path}/plate.png">{int(r['path']):,}</a></td>
<td><a href="{path}.lean">{int(r['time']):,}</a></td><td>{limit}</td></tr>""")
            details.append(f'<details id="pick-{i}"><summary>Order {i} · {d} and {e} · {r["length"]} letters</summary>{evidence([r])}</details>')
        else:
            summary.append(head.replace('<tr ',f'<tr id="pick-{i}" ')+'<td colspan="3">Blank start open</td></tr>')
        rec.update(split=split,programs={k:returns.schedule(n,split,k,plans)[0] for k in plans})
        data.append(rec)
    extra=[dict(r,folder=FINAL)for r in rows('../central-732/extra75.csv')]
    bonus=[dict(r,folder=TEN) for r in rows('../period-732/extras10.csv')]
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">24 edges</a> · <a href="period652.html">Period 652</a> · <a href="period812.html">Period 812</a></p>
<h1>Period 732 · {total} of 189 orders proved from blank</h1>
<p>All 189 walks on this 24-edge drawing occur from blank at <strong>every rule length of 173 or more</strong>. Choose a cell for a word, its onset clocks and its proof. <a href="#pick-176">Order 176</a> closed the last gap.</p>
<p><a href="{FINAL}/Direct10.lean">All orders in Lean</a> · <a href="{FINAL}/lengths.csv">Exact lengths for each recorded history</a> · <a href="CENTRAL732.md">Search and proof report</a></p>
<p><a href="#boundary">Compare four preparations</a> · <a href="#approach732">Final approach</a> · <a href="#table732">All 189 pairs</a> · <a href="#files732">Plates and proofs</a> · <a href="PERIOD732.md">Report and reproduction</a></p>
<section class="sr-console" id="lab{p}" hidden>
<div class="six-layout">
<div><h2>Select a traversal</h2>
<p>Pick a row for <i>a, b</i> and a column for <i>c</i>. Orange underlines mark the 24 new blank proofs.</p>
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
<p>The diagram shows the part of the protected rays where a nonzero count can occur. Sites farther ahead must be untouched. <a href="{FINAL}/gates.csv">24 new approaches</a> · <a href="{TEN}/gates.csv">First 165 approaches</a> · <a href="{BASE}/gates.csv">Earlier approach clocks</a> · <a href="{BASE}/field.csv">All cell formulas</a> · <a href="{BASE}/Stencil.lean">Lean theorem</a></p>
</section>
<section class="sr-console boundary-study" id="boundary" hidden>
<h2>Four schedules, one target</h2>
<p>Compare how many times the walker crosses F and G before reaching the same target. Each left-hand schedule starts with all protected cells empty. The two extra trips at either inlet leave the final counts unchanged.</p>
<label for="alternatives">Entries at F and G</label>
<select id="alternatives"><option value="00">9 and 9 · 109 trips</option><option value="10">11 and 9 · 111 trips</option><option value="01">9 and 11 · 111 trips</option><option value="11" selected>11 and 11 · 113 trips</option></select>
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
<div class="six-links"><a id="trip-json" download>Download both schedules</a> · <a href="{FINAL}/visits.csv">24 new observations</a> · <a href="{TEN}/visits.csv">First 165 observations</a> · <a href="{TEN}/returns.py">Seed compiler</a> · <a id="alternative-proof">Schedule proof</a> · <a href="{NEW}/Supply.lean">Sufficiency proof</a> · <a href="{NEW}/Lock.lean">Why late changes fail</a></div>
</section>
<section class="sr-console" id="carry{p}" hidden>
<h2>Choose the extra turns</h2>
<p id="prefix{p}"></p>
<label for="tail{p}">Free letters · enter any sequence of L and R</label>
<input id="tail{p}" type="text" value="LRRLLRLR" maxlength="2048" spellcheck="false" autocapitalize="characters">
<p id="report{p}" role="status"></p>
<code id="encoded{p}"></code>
<div class="six-links"><a id="download{p}" download>Download this rule</a> · <a href="data/family-24/period-492/Diversity.lean">General theorem</a></div>
</section>
<script type="application/json" id="data{p}">{json.dumps(data,separators=(',',':'))}</script>
<script defer src="period572.js"></script>
<h2 id="table732">The 189 orders</h2>
<p>For the first split use 63<i>a</i> + 9<i>b</i> + <i>c</i>. The other phase has index 377 minus that number. Each row uses the smaller index. Blank-start onset and proof clocks are physical steps.</p>
<div class="sr-scroll" role="region" tabindex="0" aria-label="Period-732 orders"><table><thead><tr><th>Order</th><th>First block</th><th>Second block</th><th>Moves</th><th>Path onset</th><th>Proved from</th><th>All lengths from</th></tr></thead><tbody>{''.join(summary)}</tbody></table></div>
<h2 id="files732">Plates and certificates</h2>
<p>The table gives certified sufficient lengths. The additional 173-letter witness for order 75 brings the common bound down from 174 to 173. Other approaches may give shorter words.</p>
<p><a href="{FINAL}/fixed10.csv">Blank records</a> · <a href="{FINAL}/orders.csv">Order index</a> · <a href="{FINAL}/bounds.csv">Prefix lengths</a> · <a href="{FINAL}/kernel.txt">New kernel checks</a> · <a href="{TEN}/kernel.txt">Earlier checks</a></p>
<h3 id="extra75">Order 75 at 173 letters</h3>
{evidence(extra)}
<h3 id="extra42">A second blank rule for order 42</h3>
<p>The eastern neighbour of F’s predecessor has 21 departures here, compared with eight in the selected example. F and G still each receive nine entries. <a href="{TEN}/bonus.csv">Trip clocks</a> · <a href="{TEN}/bonus_gates.csv">Both phases</a></p>
{evidence(bonus)}
<h3>Selected examples</h3>
<div class="six-groups">{''.join(details)}</div>"""
