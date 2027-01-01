"""Rebuild the illustrated footprint → traversal → literal rule index from the atlas."""
import argparse
from compact_periods import LONG as COMPACT, trace_link
from atlas_navigation import mast, foot
import csv
import gzip
import hashlib
import io
import json
from collections import defaultdict
from html import escape
from pathlib import Path

from expansion import expansion, comparison as expansion_panel
from shape_geometry import edge_pattern, shape_word
from verify_shapes import read_rows

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "data"
REVIEW = DATA / "shape-review"
SITE = "https://lcww1.github.io/turmite-highway-atlas/"
LONG = "LLRLLLLRLLRRRRLL"


def word_order(word):
    return len(word), word


def digest(value):
    return hashlib.sha256(value.encode("ascii")).hexdigest()


def draw_id(footprint):
    # JSON arrays [u,v,0|1] keep the identifier reproducible across languages.
    a, b, edges = footprint
    payload = [a, b, [[u, v, int(h)] for u, v, h in edges]]
    return digest(json.dumps(payload, separators=(",", ":")))


def csv_text(rows):
    out = io.StringIO()
    writer = csv.DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    return out.getvalue()


def link(url, text):
    return f'<a href="{escape(url, quote=True)}">{escape(str(text))}</a>'


def plural(n, singular, plural_form=None):
    return f"{n:,} {singular if n == 1 else (plural_form or singular + 's')}"


def cohort_rules(cohort):
    return {r["rule"] for r in read_rows(DATA / "frontier/records.csv") if r["cohort"] == cohort}


def collect():
    catalogue = sorted(read_rows(DATA / "highways.csv"), key=lambda r: word_order(r["rule"]))
    representatives = {}
    groups = {}
    # Retain the published lead plate and source when an earlier-sorting word joins a group.
    ten_billion = cohort_rules("Ten billion")
    hundred_billion = cohort_rules("Hundred billion")
    late_twelve = {r["rule"] for r in read_rows(DATA / "late-twelve/records.csv")}
    radeon = {r["rule"] for r in read_rows(DATA / "radeon-twelve/records.csv")}
    ten_twelve = {r["rule"] for r in read_rows(DATA / "radeon-ten/records.csv")}
    for row in sorted(catalogue, key=lambda r: (r["rule"] in hundred_billion, r["rule"] in ten_twelve, r["rule"] in radeon, r["rule"] in late_twelve, r["prior_status"] == "Priority unassessed", r["rule"] in ten_billion)):
        name = row["trace_rule"]
        if name not in representatives:
            if name in COMPACT:
                info = COMPACT[name]
                sid,tid = info["shape_id"],info["traversal_id"]
                step,edges = info["size"][-2:]
                a,b = step,step
            else:
                turns = "".join(name[int(s["read"])] for s in read_rows(DATA / "traces" / (name + ".csv")))
                footprint = edge_pattern(turns)
                sid, tid = draw_id(footprint), digest(shape_word(turns))
                a,b,edges = footprint[0],footprint[1],len(footprint[2])
            representatives[name] = sid, tid
            if sid not in groups:
                groups[sid] = dict(id=sid, rep=name, a=a, b=b,
                                   edges=edges, rules=[], traversals=defaultdict(list), witnesses=[])
        sid, tid = representatives[name]
        groups[sid]["rules"].append(row)
        groups[sid]["traversals"][tid].append(row)
    review = [r for r in read_rows(REVIEW / "assessments.csv") if r["shape_witness_number"]]
    wanted = {r["shape_witness_number"] for r in review}
    witnesses = {}
    for file in sorted(REVIEW.glob("*-replays.csv.gz")):
        with gzip.open(file, "rt") as f:
            for r in csv.DictReader(f):
                if r["number"] in wanted:
                    witnesses[r["number"]] = r
    for r in review:
        sid, _ = representatives[r["rule"]]
        ex = witnesses[r["shape_witness_number"]]
        assert draw_id(edge_pattern(ex["turns"])) == sid
        tid = digest(shape_word(ex["turns"]))
        groups[sid]["witnesses"].append(dict(number=ex["number"], word=ex["word"], period=int(ex["published_period"]),
                                               traversal=tid, source=r["source"], date=r["witness_record_date"], target=r["rule"]))
    return catalogue, representatives, groups


def assessment(group):
    statuses = {r["shape_status"] for r in group["rules"]}
    if group["witnesses"] or statuses.intersection({"Earlier footprint", "Earlier rule report"}):
        return "Previously reported drawing"
    if "Apparently new footprint" in statuses:
        return "Apparently new drawing in reviewed sources"
    for edition in ("v1.13.0","v1.16.0","v1.27.0","v1.30.0"):
        if f"In {edition} · priority open" in statuses:
            return f"Recorded in {edition}, historical priority open"
    if "In v1.24.0 · priority open" in statuses:
        return "Recorded in v1.24.0, historical priority open"
    if "In v1.21.0 · priority open" in statuses:
        return "Recorded in v1.21.0, historical priority open"
    return "Drawing priority unassessed"


def document(title, section, body, depth=""):
    return f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)} · Turmite Highway Atlas</title><link rel="stylesheet" href="{depth}atlas.css"><link rel="stylesheet" href="{depth}navigation.css"></head>
<body>{mast(section, depth)}
<main id="main" class="wrap shape-index">{body}</main>{foot(depth)}</body></html>
'''


def group_page(group, additions=None):
    rep, rules = group["rep"], group["rules"]
    ordered = sorted(group["traversals"].items(), key=lambda t: (int(t[1][0]["least_period"]), word_order(t[1][0]["rule"])))
    witnesses = list({w["number"]: w for w in group["witnesses"]}.values())
    status = assessment(group)
    prior = next((r for r in rules if r["shape_status"] in ("Earlier footprint", "Earlier rule report")), rules[0])
    source = (link(witnesses[0]["source"], "Earlier volunteer example") if witnesses else
              link(prior["geometry_source"] or prior["source"], "Cited source for " + prior["rule"]))
    parts = [f'<p class="breadcrumb">{link("../shapes.html", "All drawings")}</p>',
             f'<h1>The <code>{rep}</code> drawing</h1>',
             f'<p>{plural(len(rules), "atlas rule")} · {plural(len(ordered), "atlas traversal")} · '
             f'{group["edges"]:,} edges per shortest spatial repeat ({group["a"]}, {group["b"]}) up to grid symmetry.</p>',
             f'<p>{status}. {source}.</p>',
             f'<a class="shape-plate" href="../index.html#{rep}"><img src="../images/{rep}.png" width="1000" height="470" '
             f'alt="Twelve periods of {rep} and an enlargement of one period"></a>']
    if rep in COMPACT:
        info = COMPACT[rep]
        sheet = info["sheet"]
        parts.append(f'<p><a href="../data/{sheet}/{rep}-detail.png">Full-resolution period map</a> · '
                     f'<a href="../{sheet}.html#{rep}">Inspect diagonal crossings and all three clocks</a></p>')
        if info["size"][-2]==14:
            other = next(r for r in COMPACT.values() if r["rule"]!=rep and r["size"][-2]==14)
            parts.append('<section id="long-pair"><h2>Two drawings with a 14-cell repeat</h2>'
                         '<p>Adding one L at the end changes the drawing. The fifteen-letter rule advances 312 spatial repeats over 34,911,892 moves, with 20,189 edges per repeat. The sixteen-letter one advances 24 repeats over 1,769,928 moves, with 13,749 edges per repeat.</p>'
                         +link(other["shape_id"][:20]+".html", "Compare "+other["rule"])+'</section>')
    if rep in ("LLRLRLRRL","LLRRRLRR"):
        longer, = [r for r in rules if len(r["rule"])==16 and r["prior_status"]!="Priority unassessed"]
        parts.append('<section id="shorter"><h2>Two lengths on one drawing</h2>'
                     +f'<p>The shorter rule takes {int(rules[0]["least_period"]):,} moves. '
                     +link("../index.html#"+longer["rule"],longer["rule"])
                     +f' covers the same edges in {int(longer["least_period"]):,} moves, in a different order.</p></section>')
    if rep == "LLRRLRLRL":
        from drawing_620 import panel
        parts.append(panel())
    if additions is not None:
        parts.append(expansion_panel(group, additions))
    if rep == "LRLRLRRLR":
        from drawing_512 import panel
        parts.append(panel())
    if rep == "LLLLRLRRL":
        from drawing_484 import panel
        from drawing_1772 import panel as longer_walk
        parts.append(longer_walk())
        parts.append(panel())
    if rep in ("LLLLRRLR", "LLLLRLRR"):
        from departures import panel
        parts.append(panel(rep, int(rules[0]["least_period"])))
    if rep == "LRRRLRRL":
        from drawing_564 import comparison
        parts.append(comparison())
    if group["id"] == "a4f247deee76e60d0f997f63f8905374304ac8f6b383148226f248231e0aa473":
        parts.append('<section><h2>Ways to cover 24 edges</h2><p>The smallest spatial repeat advances one cell along each axis. '
                     'Four traversals illustrated before v1.5.0 take 118, 204, 228 and 268 moves per path period. '
                     'The v1.5.0 addition takes 332 moves and advances two cells east and two south. Its 5-, 10- and 15-letter spellings have distinct colour traces. '
                     + link("../index.html#LLLRL","Inspect the period-332 plate") + '.</p></section>')
        parts.append('<p>'+link("../family24.html","Explore four 332-move orders and the 132 recorded rules on these edges")+'. '+link("../selection.html","Which blank starts choose these orders?")+'</p>')
        parts.append('<p>'+link("../multiplicity.html","Why the busiest cells force the opening, and five further traversals from blank")+'</p>')
        parts.append('<p>'+link("../period1292.html","All 1,456 period-1,292 orders")+'</p>')
        parts.append('<p>'+link("../period1212.html","All 1,170 period-1,212 orders")+'</p>')
        parts.append('<p>'+link("../period1132.html","All 924 period-1,132 orders")+'</p>')
        parts.append('<p>'+link("../period1052.html","All 715 period-1,052 orders")+'</p>')
        parts.append('<p>'+link("../period972.html","All 540 period-972 orders")+'</p>')
        parts.append('<p>'+link("../period892.html","All 396 period-892 orders")+'</p>')
        parts.append('<p>'+link("../period812.html","All 280 period-812 orders")+'</p>')
        parts.append('<p>'+link("../period732.html","All 189 period-732 orders")+'</p>')
        parts.append('<p>'+link("../period652.html","All 120 period-652 orders from blank")+'</p>')
        parts.append('<p>'+link("../period572.html","All 70 period-572 orders from blank")+'</p>')
        parts.append('<p>'+link("../period492.html","All 36 period-492 orders at 64 letters")+'</p>')
        parts.append('<p>'+link("../period412.html","All 15 period-412 orders at one rule length")+'</p>')
        parts.append('<p>'+link("../realisation.html","Choose a split, inspect the entrance and construct a blank-start rule")+'</p>')
        parts.append('<section id="exceptional"><h2>Three longer rules on these edges</h2>'
                     '<p>The blank-start walks at lengths 65, 143 and 283 take 5,132, 11,372 and 22,572 moves. Each covers the 24 edges of this drawing with a different traversal. '
                     +link("../exceptions.html","Compare the three plates and the 29-right-turn blocks")
                     +'. These longer words are outside the catalogue totals above.</p></section>')
    if group["id"].startswith("91bc7006e78512e53b53"):
        parts.append('<p>'+link("../period1132.html#competing","The 21-turn entrance explains periods 788, 844 and 900.")+'</p>')
    if group["id"][:20] in ("91bc7006e78512e53b53","ea8722f0ede9ff9664c5"):
        periods="788 and 844" if group["id"].startswith("91bc") else "3,912"
        parts.append('<p>In the shared suffix study, this drawing appears at '+link("../period1052.html#competing","period "+periods)+'. Once the ant enters that highway, later rule choices cannot change the outcome.</p>')
    if group["id"] == "91bc7006e78512e53b5327797f6630ea3dfe913437d5296026e3f10ea1cc3ec0":
        pair = [r for r in rules if r["rule"] in ("LLLLLRL", "LLLLLRLLLLLLRL")]
        from single_right import panel
        parts.append(panel(rules))
        parts.extend(['<section id="period-340"><h2>Same path, 16 moves apart</h2>',
                      '<p>Both rules start repeating their path at move <strong>2,380,778,934</strong>. The incoming heading joins one move later. '
                      'Every 340 moves the ant travels two cells east and two north. Each plate starts when the colours also repeat.</p>',
                      '<div class="drawing-grid">'])
        for row in pair:
            word = row["rule"]
            parts.append(f'<article><a href="../index.html#{word}"><img src="../{row["image"]}" width="1000" height="470" '
                         f'alt="Period-340 plate for {word}"><h3>{word}</h3></a>'
                         f'<p>First repeating full event <strong>{int(row["full_onset"]):,}</strong></p></article>')
        parts.extend(['</div><p>Compare a read with the one 340 moves later, two cells east and two north. '
                      'After the shorter rule settles, just two comparisons still fail for the longer rule.</p>',
                      '<ul><li>Move 2,380,779,270 gives 13 and 6. In seven colours both are 6.</li>'
                      '<li>Move 2,380,779,271 gives 7 and 0. In seven colours both are 0.</li></ul>',
                      '<p>Both pairs give left turns. The path stays the same while the longer rule retains a distinction between the colours. '
                      'From move 2,380,779,272 every read agrees too.</p>',
                      '<p>One cell receives 28 departures in the repeating strip. Its turns require four copies of <code>LLLLLRL</code> '
                      'up to reflection. Only these two L-first rules through length 16 can follow this traversal. '
                      + link("../data/period-340/certificate.json", "Departure order and evidence") + " · "
                      + link(pair[0]["source"], "Earlier report for the mirror rule") + '</p></section>'])
    if rep == "LLRLRLR":
        from drawing_196 import comparison
        parts.append(comparison())
    featured_rules = [r for r in rules if r["rule"] in ("LLLLLRLRR", "LLLRLRRRRL")]
    if featured_rules:
        parts = parts[:-1]  # These two plates are shown together below.
        parts.extend(['<h2>First illustrated in v1.3.0</h2>',
                      '<p>One rule takes 216 moves and the other takes 168 to cover the same 29 edges per spatial repeat. Both traversals have published turn cycles. The onsets below count moves from the blank lattice.</p>',
                      '<div class="drawing-grid">'])
        for row in featured_rules:
            word = row["rule"]
            parts.append(f'<article><a href="../index.html#{word}"><img src="../{row["image"]}" width="1000" height="470" alt="Highway plate for {word}"><h3>{word}</h3></a>'
                         f'<p>{int(row["least_period"]):,} moves per period · path onset {int(row["path_onset"]):,}</p>'
                         f'<p>{link(row["source"], "Volunteer record")} · {link(row["geometry_source"], "Published turn cycle")}</p></article>')
        parts.append('</div>')
    if any(r["rule"] == "LLRLLLLRLLRLLRRR" for r in rules):
        parts.extend(['<section id="comparison"><h2>2,788 and 980 moves on the same drawing</h2>',
            '<p>Both paths cover 201 unit edges per smallest diagonal repeat. To travel eight cells along each axis, the atlas rule takes 2,788 moves and MrCamoga’s rule takes two 980-move periods, or 1,960 moves.</p>',
            '<a href="../data/shape-review/p2788-p980.png"><img class="comparison" src="../data/shape-review/p2788-p980.png" width="1485" height="1006" alt="Aligned highway paths with identical edges coloured by the different numbers of crossings"></a>',
            '<p>The earlier rule begins repeating position at move 27,892,664. The atlas rule does so at 126,542,106. '
            + link(witnesses[0]["source"], "Volunteer record of 11 October 2026") + ' · '
            + link("../data/shape-review/histogram-replays.csv.gz", "Certified volunteer turns") + '.</p></section>'])
    if any(r["rule"] == LONG for r in rules):
        parts.extend(['<section id="comparison"><h2>35,592 and 35,156 moves on the same edges</h2>',
          '<p>Both highways cover 6,605 distinct unit edges per spatial repeat. The 16-letter atlas rule takes 436 extra moves to cover the same repeat. The volunteer rule has 29 letters. Its entry is dated 29 August 2026.</p>',
          '<a href="../data/shape-review/long-traversals.png"><img class="comparison" src="../data/shape-review/long-traversals.png" width="1200" height="560" alt="Two aligned highway strips and a map highlighting the 495 edges with different crossing counts"></a>',
          '<div class="scroller"><table><thead><tr><th>Blank-start rule</th><th>Least period</th><th>Path onset</th><th>Pose onset</th><th>Full onset</th><th>Drift (E, N)</th></tr></thead><tbody>',
          f'<tr><td>{link("../index.html#"+LONG,LONG)}</td><td>35,592</td><td>185,636,413</td><td>185,636,414</td><td>185,636,415</td><td>(−68, −68)</td></tr>',
          f'<tr><td>{link(next(w["source"] for w in witnesses if w["number"]=="478428292"),"Volunteer 478,428,292")}</td><td>35,156</td><td>26,248,957</td><td>26,248,958</td><td>26,248,959</td><td>(+68, −68)</td></tr></tbody></table></div>',
          '<p>In the alignment shown, 6,110 edges have the same crossing count and 495 differ. The strips are aligned by grid symmetry. The table retains each rule’s physical coordinates. The earlier drawing is established. The 35,592-move traversal and the highway determination for that literal rule appear new in the sources reviewed. '
          +link("../data/shape-review/long-comparison.json","Replay evidence")+" · "+link("../data/traces/"+LONG+".csv","35,592 departures")+" · "+link("../data/shape-review/volunteer-478428292-period.csv","35,156 departures")+'.</p></section>'])
    parts.append('<h2>Atlas traversals</h2><p>Open a traversal to see its blank-start rules. Rules in one group follow the same primitive turn cycle up to phase and reflection.</p>')
    for tid, members in ordered:
        ref = members[0]
        heading = f'{int(ref["least_period"]):,} moves · {ref["rule"]} · {plural(len(members), "rule")}'
        earlier = next((r for r in members if r["traversal_status"] in ("Earlier traversal", "Earlier rule report")), None)
        assessment_row = earlier or ref
        priority = "Previously reported traversal" if earlier else assessment_row["traversal_status"]
        evidence = assessment_row["source"]
        if priority in ("Archived in v1.21.0","Archived in v1.24.0"):
            evidence = assessment_row["second_source"]
        if assessment_row["traversal_status"] == "Earlier traversal":
            evidence = assessment_row["geometry_source"] or evidence
        onset_values = [int(r["path_onset"]) for r in members]
        low, high = min(onset_values), max(onset_values)
        clocks = f"Path onset {low:,} moves." if low == high else f"Path onsets range from {low:,} to {high:,} moves."
        parts.append(f'<details id="t-{tid[:20]}"><summary>{escape(heading)}</summary><p>{priority}. {clocks} '
                     f'{link(evidence, "Source record")} · {link("../"+trace_link(ref["trace_rule"])[0], trace_link(ref["trace_rule"])[1])}.</p><div class="member-list">')
        parts.extend(link("../index.html#" + r["rule"], r["rule"]) for r in members)
        parts.append('</div></details>')
    if witnesses:
        parts.append('<h2>Cited volunteer comparisons</h2><p>These numbered records were individually checked in the atlas shape review.</p><ul>')
        for w in witnesses:
            tid = w["traversal"]
            match = (link("#t-"+tid[:20], "Matching atlas traversal") if tid in group["traversals"]
                     else "Distinct from the listed atlas traversals")
            parts.append(f'<li>{link(w["source"], "Volunteer "+format(int(w["number"]),","))} · '
                         f'<code>{w["word"]}</code> · {w["period"]:,} moves · {match}.</li>')
        parts.append('</ul>')
    parts.append('<p>'+link("../data/shape-members.csv","Download the rule and traversal mapping")+'</p>')
    return document(rep + " drawing", "Drawings", '<p class="breadcrumb"><a href="../shapes.html#browse">← All drawings</a></p>' + "\n".join(parts), "../")


def build():
    catalogue, repmap, groups = collect()
    summaries, memberships, cards, markdown = [], [], [], []
    sections = {}
    old_set,new_set = expansion(13),expansion(14)
    latest = expansion(15)
    final_set = expansion(16)
    added = {**old_set, **new_set, **latest, **final_set}
    assert len(added)==len(old_set)+len(new_set)+len(latest)+len(final_set)
    shorter = {r["shape_id"] for r in read_rows(DATA/"expansion-short/members.csv") if r["already_indexed"]=="0"}
    assert len(shorter)==8 and shorter.isdisjoint(added)
    sheet16 = defaultdict(list)
    for report in read_rows(DATA/"sixteen/certificates.csv"):
        sheet16[report["shape_id"]].append(report)
    assert len(sheet16)==434 and set(sheet16)<=set(groups)
    ten_billion = cohort_rules("Ten billion")
    hundred_billion = cohort_rules("Hundred billion")
    for sid, g in groups.items():
        rep, rules = g["rep"], g["rules"]
        url = "shapes/" + sid[:20] + ".html"
        assert url not in sections
        matches = added.get(sid, [])
        sections[url] = group_page(g, added.get(sid))
        category = "frontier" if rules[0]["shape_status"] == "Frontier addition" else "existing"
        if rep in hundred_billion:
            category = "hundred-billion"
        elif rep in ten_billion:
            category = "ten-billion"
        if sid in old_set:
            category = "shared" if matches else "added"
        elif sid in new_set:
            category = "next-shared" if matches else "next"
        elif sid in latest:
            category = "15-shared" if matches else "15"
        elif sid in final_set:
            category = "16"
        elif sid in shorter:
            category = "short"
        periods = sorted({int(r["least_period"]) for r in rules})
        nt = len(g["traversals"])
        summaries.append(dict(shape_id=sid, representative=rep, spatial_repeat_major=g["a"], spatial_repeat_minor=g["b"],
                              edges_per_repeat=g["edges"], atlas_traversals=nt, atlas_rules=len(rules),
                              periods="|".join(map(str, periods)), drawing_assessment=assessment(g), page=url))
        for row in rules:
            tid = repmap[row["trace_rule"]][1]
            memberships.append(dict(rule=row["rule"], trace_rule=row["trace_rule"], shape_id=sid, traversal_id=tid,
                                    least_period=row["least_period"], path_onset=row["path_onset"], pose_onset=row["pose_onset"],
                                    full_onset=row["full_onset"], dx=row["dx"], dy=row["dy"]))
        words = " ".join([r["rule"] for r in rules] + [w["word"] for w in g["witnesses"]])
        period_keys = " ".join(map(str, sorted(set(periods) | {w["period"] for w in g["witnesses"]})))
        words += "".join(" "+r["rule"] for r in matches)
        period_keys += "".join(" "+r["period"] for r in matches)
        sheet_link = ""
        if sid in sheet16:
            more = sheet16[sid]
            words += "".join(" "+r["rule"] for r in more)
            period_keys += "".join(" "+r["period"] for r in more)
            url16 = "sixteen.html?scope=same#"+more[0]["rule"]
            sheet_link = '<p>'+link(url16,plural(len(more),"walk")+" on the length-16 sheet")+'</p>'
        cards.append(f'<article data-sheet16="{int(bool(sheet_link))}" data-set="{category}" data-words="{words}" data-periods="{period_keys}"><a href="{url}"><img loading="lazy" '
                     f'src="images/{rep}.png" alt="Highway plate for {rep}" width="1000" height="470"><h2>{rep}</h2></a>'
                     f'<p>{plural(nt,"traversal")} · {plural(len(rules),"rule")} · {g["edges"]:,} edges per repeat</p><p class="caption">{assessment(g)}</p>{sheet_link}</article>')
        markdown.append(f'| [{rep}]({SITE}{url}) | {g["a"]}, {g["b"]} | {g["edges"]:,} | {nt:,} | {len(rules):,} | [{rep}](../{rules[0]["page"]}) |')
    memberships.sort(key=lambda r: word_order(r["rule"]))
    ntrav = len({r["traversal_id"] for r in memberships})
    intro = (f'{len(groups):,} distinct repeating drawings, {ntrav:,} ordered traversals and {len(catalogue):,} proved literal rules. '
             'Choose a drawing to see the traversals that produce it and the rules for each traversal.')
    long_url = "shapes/" + repmap[LONG][0][:20] + ".html#comparison"
    new_url = "shapes/" + repmap["LLLLLRLRR"][0][:20] + ".html"
    parts = ['<h1>Highway drawings</h1><p>'+intro+'</p>',
             '<p>A drawing groups the repeating unit edges up to translation, rotation and reflection. A traversal keeps the order of turns. '
             +link(long_url,'Compare the 35,592- and 35,156-move highways')+'.</p>',
             '<p class="index-links"><a href="frontier.html">1,244 frontier highways</a> · '+link("studies.html#geometry","Guided comparisons")+' · '+link("guide.html#drawings","How drawings are grouped")+' · '+link("data/shapes.csv","Drawing table (CSV)")+' · '+link("data/shape-members.csv","Rule and traversal mapping (CSV)")+'</p>',
             '<details class="updates"><summary>Drawing studies and additions by release</summary>',
             '<p>New study · '+link("period1292.html","All 1,456 period-1,292 orders from blank")+'</p>',
             '<p>'+link("period1212.html","All 1,170 period-1,212 orders from blank")+'</p>',
             '<p>'+link("period1132.html","All 924 period-1,132 orders from blank")+'</p>',
             '<p>'+link("period1052.html","All 715 period-1,052 orders from blank")+'</p>',
             '<p>'+link("period972.html","All 540 period-972 orders from blank")+'</p>',
             '<p>'+link("period892.html","All 396 period-892 orders from blank")+'</p>',
             '<p>'+link("period812.html","All 280 period-812 orders from blank")+'</p>',
             '<p>'+link("period732.html","All 189 period-732 orders from blank")+'</p>',
             '<p>'+link("period652.html","The 120 period-652 orders and the eight boundary inlets")+'</p>',
             '<p>'+link("period572.html","All 70 period-572 orders at 72 letters")+'</p>',
             '<p>Related study · '+link("period492.html","All 36 period-492 orders from blank")+'</p>',
             '<p>Related study · '+link("period412.html","All 15 period-412 orders at length 55")+'</p>',
             '<p>Related study · '+link("realisation.html","Blank proofs and a construction for prescribed orders")+'</p>',
             '<p>Related study · '+link("multiplicity.html","Departure counts, suffix changes and five new orders")+'</p>',
             '<p>Related study · '+link("selection.html","All four 332-move orders from blank")+'</p>',
             '<p>Related study · '+link("family24.html","Four orders, one 24-edge drawing and the length-five entrance")+'</p>',
             '<p>Added in v1.34.0 · '+link("shapes.html?set=short#browse","Eight shorter drawings")+' · '+link("shapes/acf250d4077a893a2357.html#shorter","260 and 264 moves")+' · '+link("shapes/37e7f3c79caeb3787bdb.html#shorter","1,940 and 3,172 moves")+'</p>',
             '<p>Added in v1.33.0 · '+link("shapes.html?set=16#browse","224 drawings from 249 sixteen-letter rules")+' · '+link("shapes.html?set=sheet16#browse","All 434 drawings on the sheet")+' · '+link("shapes/08be7819ff361ee04b69.html#length16","Four walks on 38 edges")+'</p>',
             '<p>Added in v1.31.0 · '+link("shapes.html?set=15#browse","154 drawings from 174 fifteen-letter rules")+' · '+link("shapes.html?set=shared16#browse","61 also found at length sixteen")+' · '+link("shapes/28c5d3d4669e100d41ad.html#long-pair","Compare the two long 14-cell repeats")+'</p>',
             '<p>Added in v1.28.0 · '+link("shapes.html?set=14#browse","111 drawings from 132 fourteen-letter rules")+' · '+link("shapes.html?set=shared15#browse","44 also found among the fifteen-letter reports")+'</p>',
             '<p>Added in v1.25.0 · '+link("shapes.html?set=13#browse","72 drawings from 109 thirteen-letter rules")+' · '+link("shapes.html?set=shared#browse","32 also found among the fourteen-letter reports")+'</p>',
             '<p>Added in v1.22.0 · '+link("shapes/"+repmap["LLRRLRLRL"][0][:20]+".html#crossings","Three walks on the 32-edge strip")+'</p>',
             '<p>Added in v1.19.0 · '+link("shapes/"+repmap["LLLLLRLRRL"][0][:20]+".html#equal-distance","How adding one L changes the cost of six repeats")+'</p>',
             '<p>Added in v1.15.0 · '+link("shapes/"+repmap["LRLRLRRLR"][0][:20]+".html#half-step","LRLRLRRLR · the 11 edges that rule out a half shift")+'</p>',
             '<p>Added in v1.14.0 · '+link("shapes/"+repmap["LLLLRLRRL"][0][:20]+".html#comparison","Two 484-move paths that agree for exactly half a period")+'</p>',
             '<p>Beyond length 16 · '+link("single-right.html","Twelve blank starts and six balanced seeds on the 20-edge drawing")+'</p>',
             '<p>Added in v1.11.0 · '+link("shapes/"+repmap["LLLLRLRR"][0][:20]+".html#departures","LLLLRLRR · 20 departures from one cell in the period-996 highway")+'</p>',
             '<p>Added in v1.10.0 · '+link("shapes/"+repmap["LLLLRRLR"][0][:20]+".html#departures","LLLLRRLR · 31 departures from one cell in the period-922 highway")+'</p>',
             '<p>Added in v1.9.0 · '+link("shapes/"+repmap["LRRRLRRL"][0][:20]+".html#comparison","Two 564-move walks that agree on every two-step count")+'</p>',
             '<p>Added in v1.8.0 · '+link("shapes/"+repmap["LLLLLLRL"][0][:20]+".html#single-right","Why the period grows by 56 moves at each length from 7 to 28")+'</p>',
             '<p>Added in v1.7.0 · '+link("shapes/"+repmap["LLRLRLR"][0][:20]+".html#comparison","Ten ways to cover a 40-edge drawing")+'</p>',
             '<p>Added in v1.6.0 · '+link("shapes/"+repmap["LLLLLRL"][0][:20]+".html#period-340","One period-340 path, two colour onsets")+'</p>',
             '<p>Added in v1.5.0 · '+link("shapes/"+repmap["LLLRL"][0][:20]+".html","A fifth traversal of the 24-edge drawing")+'</p>',
             '<p>First added in v1.3.0 · '+link(new_url,"The 216- and 168-move traversals of one drawing")+'</p>',
             '</details>',
             '<div class="shape-search" id="browse" hidden><label>Show<select id="shape-set"><option value="all">All drawings</option><option value="frontier">375 frontier additions</option><option value="hundred-billion">118 from 100 billion moves</option><option value="ten-billion">124 from ten billion moves</option><option value="short">Eight shorter additions</option><option value="16">224 additions from length 16</option><option value="sheet16">All 434 on the length-16 sheet</option><option value="15">154 additions from length 15</option><option value="shared16">61 with length-16 matches</option><option value="14">111 additions from length 14</option><option value="shared15">44 with length-15 matches</option><option value="13">72 additions from length 13</option><option value="shared">32 with length-14 matches</option></select></label><label>Find an exact rule or period<input type="search" id="shape-search" autocomplete="off" placeholder="e.g. LLR or 268"></label><p id="shape-count" aria-live="polite"></p></div>',
             '<div class="drawing-grid">'+"\n".join(cards)+'</div><script defer src="shape-search.js?v=37"></script>']
    from single_right import extension_body
    sections["single-right.html"] = document("Lengths 17 through 28",
        "Studies", extension_body())
    from exception_study import study
    from period1292 import study as study1292
    sections["period1292.html"] = document("All 1,456 period-1,292 orders", "Studies", study1292())
    from period1212 import study as study1212
    sections["period1212.html"] = document("All 1,170 period-1,212 orders", "Studies", study1212())
    from period1132 import study as study1132
    sections["period1132.html"] = document("All 924 period-1,132 orders", "Studies", study1132())
    from period1052 import study as study1052
    sections["period1052.html"] = document("All 715 period-1,052 orders", "Studies", study1052())
    from period972 import study as study972
    from period892 import study as study892
    sections["period972.html"] = document("All 540 period-972 orders", "Studies", study972())
    sections["period892.html"] = document("All 396 period-892 orders", "Studies", study892())
    from period812 import study as study812
    sections["period812.html"] = document("All 280 period-812 orders", "Studies", study812())
    from period732 import study as study732
    sections["period732.html"] = document("All 189 period-732 orders", "Studies", study732())
    from period572 import study as order_study
    sections["period652.html"] = document("All 120 period-652 orders", "Studies", order_study(9))
    sections["period572.html"] = document("All 70 period-572 orders", "Studies", order_study())
    from period492 import study as complete_seven
    sections["period492.html"] = document("All 36 period-492 orders", "Studies", complete_seven())
    from period412 import study as complete_six
    sections["period412.html"] = document("All 15 period-412 orders", "Studies", complete_six())
    from realisation import study as make_study
    sections["realisation.html"] = document("Choose a traversal from blank", "Studies", make_study())
    from multiplicity import study as multiplicity_study
    sections["multiplicity.html"] = document("How often is a cell used?", "Studies", multiplicity_study())
    from selection import study as selection_study
    sections["selection.html"] = document("Which order does a blank start choose?", "Studies", selection_study())
    from family24 import study as five_study
    sections["family24.html"] = document("Four ways to take 332 steps", "Studies", five_study())
    sections["exceptions.html"] = document("Three single-right exceptions", "Studies", study())
    sections["shapes.html"] = document("Shape index", "Drawings", "\n".join(parts))
    sections["catalogue/shapes.md"] = ("# Highway shape index\n\n"+intro+" [Illustrated index]("+SITE+"shapes.html) · "
        +"[Compare the 35,592- and 35,156-move highways]("+SITE+long_url+") · [All rule-to-traversal memberships](../data/shape-members.csv)\n\n"
        +"| Drawing | Spatial repeat | Edges per repeat | Traversals | Rules | Representative card |\n|---|---|---:|---:|---:|---|\n"
        +"\n".join(markdown)+"\n")
    sections["data/shapes.csv"] = csv_text(summaries)
    sections["data/shape-members.csv"] = csv_text(memberships)
    sections["data/shape-map.js"] = "const atlasShapePages = "+json.dumps({w:sid[:20] for w,(sid,_) in repmap.items()}, separators=(",",":"))+";\n"
    return sections


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare generated files with this checkout")
    args = parser.parse_args()
    sections = build()
    if args.check:
        for name, text in sections.items():
            if (ROOT / name).read_bytes() != text.encode():
                raise SystemExit("Shape index differs at "+name)
        if set((ROOT / "shapes").glob("*.html")) != {ROOT / k for k in sections if k.startswith("shapes/")}:
            raise SystemExit("Unexpected or missing shape pages")
    else:
        for name, text in sections.items():
            path = ROOT / name
            path.parent.mkdir(exist_ok=True, parents=True)
            path.write_text(text)
    print(f"{sum(k.startswith('shapes/') for k in sections)} shape pages")


if __name__ == "__main__":
    main()
