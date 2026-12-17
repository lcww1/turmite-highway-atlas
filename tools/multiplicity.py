"""The site counts, latest suffix switches and other lengths of the 29-right family."""
from pathlib import Path
import csv
import json

BASE = "data/family-24/multiplicity"
ROOT = Path(__file__).resolve().parents[1]
PROFILES = [(1,-2),(2,-3),(3,-3),(4,-5),(5,-4),(6,-3),(5,-4),(4,-5),
            (3,-3),(2,2),(2,1),(2,-3),(1,-2)]
SPLITS = ["158 + 174","166 + 166","174 + 158","182 + 150"]


def read(name):
    with (ROOT/BASE/name).open() as f:
        return list(csv.DictReader(f))


def study():
    switches,rules = read("switches.csv"),read("rules.csv")
    buttons = "".join(f'<button type="button" data-length="{n}">{n}</button>' for n in [5,65,143,283])
    choices = "".join(f'<button type="button" data-switch="{c}">{label}</button>' for c,label in enumerate(SPLITS))
    bars = []
    for k,(a,b) in enumerate(PROFILES,-6):
        label = f'{a if a!=1 else ""}n {"−" if b<0 else "+"} {abs(b)}'
        bars.append(f'<div data-slope="{a}" data-offset="{b}" class="{"peak" if k==-1 else ""}">'
                    f'<span>{k}</span><i><b></b></i><strong>{5*a+b}</strong><span>{label}</span></div>')
    cases = []
    for s in switches:
        cases.append(f"""<tr><th scope="row">{SPLITS[int(s['c'])]}</th><td>{int(s['switch']):,}</td>
<td>{int(s['path'])-int(s['switch'])}</td><td>{s['read']} · {s['old']} → {s['new']}</td>
<td>{SPLITS[int(s['destination'])]}</td><td>{int(s['witness']):,}</td></tr>""")
    plates = []
    for s in rules:
        n,i,w = s["n"],s["index"],s["rule"]
        folder = f"{BASE}/{n}-{i}"
        triples = ["("+", ".join(s[j] for j in field)+")" for field in ["abc","ABC"]]
        plates.append(f"""<section id="case-{n}-{i}" class="multi-case">
<h3>{int(s['length']):,} letters · period {int(s['period']):,}</h3>
<p>In the length-{n} family, {triples[0]} and {triples[1]} give <b>{int(s['first']):,} + {int(s['second']):,}</b> moves. Drift ({s['dx']}, {s['dy']}).</p>
<a href="{folder}/plate.png"><img loading="lazy" src="{folder}/plate.png" width="1000" height="470" alt="Twelve repeats and one period of the {len(w)}-letter walk, north up"></a>
<p>Path {int(s['path']):,} · Pose {int(s['pose']):,} · Full event {int(s['full']):,}</p>
<details><summary>Literal rule and evidence</summary><code class="prefix24">{w}</code>
<p><a href="{folder}/trace.csv">Full period</a> · <a href="{folder}/window.csv">Onset window</a> · <a href="exceptions.html">Original orders</a></p></details></section>""")
    return f"""<p class="breadcrumb"><a href="studies.html#geometry">Studies</a> · <a href="family24.html">The 24-edge drawing</a> · <a href="selection.html">Four blank starts</a></p>
<h1>How often is a cell used?</h1>
<p>The busiest cells on this highway receive exactly <strong>6<i>n</i> − 3 departures</strong> each. The same count holds for every traversal order in the length-<i>n</i> construction. It tells us how many letters of another rule have to agree.</p>
<p><a href="#switches">Changing the last turn that matters</a> · <a href="#plates">Five new orders</a> · <a href="MULTIPLICITY.md">Proof and experiment</a></p>
<section class="sr-console" id="frequency">
<h2>Departures per cell</h2>
<p>Choose the length of the single-right rule. Each row is a diagonal parallel to the highway. The count is for one cell far ahead, over the whole walk.</p>
<div class="sr-lengths" id="freq-picks">{buttons}</div>
<p id="peak-readout" aria-live="polite"></p>
<div class="diagonals" id="stripe" aria-label="Departures by diagonal">
<div class="key"><span>y − x</span><span>Relative to peak</span><span>Count</span><span>Formula</span></div>
{''.join(bars)}</div>
<p>Both parities have the same counts. Adding all 26 classes gives <b id="freq-sum">332</b> moves in a period.</p>
</section>
<p>A fresh site starts at colour 0. Each departure advances its colour by one. At the busiest site, a second rule must therefore reproduce the first 6<i>n</i> − 3 turns of the cyclically repeated rule, allowing an overall mirror. This is a necessary condition. <a href="{BASE}/Multiplicity.lean">Lean proof</a> · <a href="{BASE}/audit.txt">Kernel audit</a></p>
<h2 id="switches">When does the order become fixed?</h2>
<p>Take the four <a href="selection.html">46-letter rules</a> with the same first 29 letters. Keep the entire tape, position and heading. Replace the final 17 rule letters once, permanently, either at their last use or one move later.</p>
<section class="sr-console" id="switch-panel" hidden>
<h3>Choose the original order</h3>
<div class="sr-lengths" id="switch-picks">{choices}</div>
<p id="clock-detail"></p>
<div class="f24-panels" aria-live="polite">
<div><h3 id="before-title"></h3><p id="change-now"></p><a id="before-link"></a></div>
<div><h3 id="after-title"></h3><p id="change-later"></p><a id="after-link"></a></div>
</div>
<p>Original suffix <code id="suffix-original"></code><br>Replacement <code id="suffix-new"></code></p>
</section>
<script id="switch-data" type="application/json">{json.dumps(switches,separators=(',',':'))}</script>
<script defer src="multiplicity.js"></script>
<div class="sr-scroll" role="region" aria-label="Last effective suffix replacements" tabindex="0"><table>
<thead><tr><th>Original</th><th>Switch at</th><th>Before path onset</th><th>Read · turn</th><th>New order</th><th>Certified at</th></tr></thead><tbody>{''.join(cases)}</tbody></table></div>
<p>The cutoffs apply to this intervention. At the later clock all 131,072 suffix choices leave every future move unchanged. The earlier column gives one effective replacement per rule. These switched walks are experiments with two successive rules. <a href="{BASE}/switches.csv">Switch records</a></p>
<h2 id="plates">Five new orders from blank</h2>
<p><a href="realisation.html#five-proofs">All five blank-start proofs in Lean</a> · <a href="realisation.html">Construct a rule for a selected order</a></p>
<p>Each of these uses one fixed rule throughout. There are three alternative orders for length 143 and one each for 65 and 283. All five share the same 24-edge drawing. The plates begin at full-event onset.</p>
<p>We tested 1,567 primitive words through 391, 864 and 1,699 letters respectively, including the three original controls. The search stopped at a proved highway or a fixed right-turn limit. 743 candidates remain unresolved.</p>
<p><a href="{BASE}/rules.csv">Five certificates</a> · <a href="{BASE}/survey.csv">Every trial</a> · <a href="tools/verify_multiplicity.py">Verifier</a></p>
{''.join(plates)}"""
