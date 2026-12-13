"""Verify the 14 ten-letter reports from the archived traces or from blank."""
import argparse
import json
import subprocess
import tempfile
from pathlib import Path

from build_shape_index import document
from scan_shape_sources import volunteer_word
from shape_geometry import MIRROR, edge_pattern
from verify import records
from verify_shapes import common_strip_match
from verify_extensions import ROOT, compile_walkers, record
from verify_nine import cases, check_reports

DATA = ROOT/"data/ten"


def volunteer(tmp, entries):
    row = json.loads((DATA/"volunteer-575.json").read_text())
    a, = [r for r in entries if r["period"]==812]
    w = a["rule"]
    assert volunteer_word(575)==w.translate(MIRROR)
    assert (row["number"],row["highway_id"],row["period"],row["winding"])==(575,99,812,109)
    assigns = list(records(ROOT/"data/coverage/evidence/assignments.csv"))
    assert list(assigns[574].values()) == ["575","99","99","99"]
    _, turns = record(a,DATA/w/"trace.csv")
    i = row["phase"]
    assert 0<=i<812 and row["turns"]==(turns[i:]+turns[:i]).translate(MIRROR)
    if tmp:
        subprocess.run(["c++","-O3","-std=c++17",ROOT/"tools/shape_replay.cpp","-o",tmp/"number"], check=True)
        result = subprocess.check_output([tmp/"number","575","812","2","2","109","120000000"],text=True)
        assert result.split()==[str(row[k]) for k in ("clock","dx","dy","turns")]


def details(a, cycles):
    text = f'{a["edges_per_repeat"]} edges per spatial repeat'
    if a["indexed_drawing"]:
        text += f' · <a href="shapes/{a["shape_id"][:20]}.html">Drawing shared with {a["indexed_drawing"]}</a>'
    elif a["nine_drawing"]:
        text += f' · <a href="nine.html#{a["nine_drawing"]}">Drawing shared with {a["nine_drawing"]}</a>'
    if a["rule"] in cycles:
        text += f' · <a href="{cycles[a["rule"]]["source"]}">Published turns</a>'
    if a["period"]==812:
        text += ' · <a href="data/ten/volunteer-575.json">Volunteer 575 replay</a>'
    return "<p>"+text+"</p>"


def verify(tmp):
    entries = list(cases(DATA/"certificates.csv"))
    assert [a["period"] for a in entries]==[114,248,260,264,288,362,392,400,416,488,564,592,812,1772]
    assert len({r["rule"] for r in entries})==14 and sum(r["period"] for r in entries)==6972
    all_rows = [r for r in records(ROOT/"data/coverage/rules.csv") if r["length"]=="10"]
    assert len(all_rows)==512 and sum(r["status"]=="excluded" for r in all_rows)==58
    assert sum(r["status"]=="finite" for r in all_rows)==354
    assert sum(r["status"] in ("atlas","external","replay","repetition") for r in all_rows)==100
    index = {r["rule"]:r for r in records(ROOT/"data/shape-members.csv")}
    nine = {r["rule"]:r for r in cases()}
    cycles = {c["rule"]:c for c in json.loads((DATA/"cycles.json").read_text())}
    assert set(cycles)=={"LRLRRRLRRR","LLLLLLRRRL","LRLRLRLRRL"}
    assert sum(a["path"]>10**9 for a in entries)==11
    for a in entries:
        for key, rows, id_key in (("indexed_drawing",index,"shape_id"),("indexed_traversal",index,"traversal_id"),
                                  ("nine_drawing",nine,"shape_id")):
            if a[key]:
                assert rows[a[key]][id_key]==a[id_key]
        _,t = record(a,DATA/a["rule"]/"trace.csv")
        assert len(edge_pattern(t)[2])==a["edges_per_repeat"]
        if a["rule"] in cycles:
            c = cycles[a["rule"]]
            i = c["phase"]
            assert c["mirror"]==a["rule"].translate(MIRROR)
            assert 0<=i<len(t) and (t[i:]+t[:i]).translate(MIRROR)==c["turns"]
    longest, = [a for a in entries if a["period"]==1772]
    _, first_cycle = record(longest,DATA/longest["rule"]/"trace.csv")
    _, second_cycle = record(nine["LLLLRLRRL"],ROOT/"data/nine/LLLLRLRRL/trace.csv")
    assert common_strip_match(first_cycle,second_cycle)
    volunteer(tmp, entries)
    items, rows = check_reports(tmp, entries, all_rows, "ten", 10, lambda a: details(a, cycles))
    start = records(DATA/"LLLRLLRLLR/window.csv")
    left = int(start[0]["step"])
    pos = 59167953343-left
    mismatches = [(i, x["read"], y["read"]) for i,(x,y) in enumerate(
        zip(start[pos:pos+288],start[pos+288:pos+576])) if x["read"]!=y["read"]]
    assert mismatches==[(0,"6","5"),(283,"2","0")]
    late = max(entries,key=lambda a:a["path"])
    first = min(entries,key=lambda a:a["path"])
    gap = max(entries,key=lambda a:a["full"]-a["path"])
    body = f"""<p class="breadcrumb"><a href="coverage.html">Rule coverage</a> · Length 10</p>
<h1>Fourteen ten-letter highways</h1>
<p>All 98 reported highways among the 512 ten-letter rules now have propagation proofs. Two further words repeat the five-letter <a href="sweep.html">LRLRL and LRRLR highways</a>, bringing the count to 100. Another 58 rules have proofs excluding highways and 354 remain unresolved.</p>
<p>Tim McNamara reported the mirrored words. The blank replays here agree on all 14 periods, displacements and path onsets after the fixed coordinate conversion. A separate forward walk checked all 6,972 departures. For periods 362, 392 and 812 we also matched <a href="data/ten/cycles.json">the earlier turn sequences</a>. Each diagram begins at the first repeating full event.</p>
<h2>How long does it take to settle?</h2>
<p>The first repeating position ranges from <a href="#{first['rule']}">{first['path']:,}</a> to <a href="#{late['rule']}">{late['path']:,}</a> moves. Eleven of the fourteen take more than a billion moves. The longest wait between a repeating path and a repeating full event is <strong>{gap['full']-gap['path']:,} moves</strong> for <a href="#{gap['rule']}">{gap['rule']}</a>.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Onsets in completed moves"><table><thead><tr><th>Rule</th><th>Period</th><th>Drift</th><th>Path</th><th>Heading too</th><th>Full event</th><th>Full − path</th></tr></thead>
<tbody>{''.join(rows)}</tbody></table></div>
<h2>Two readings delay the clock</h2>
<p>For <a href="#LLLRLLRLLR">LLLRLLRLLR</a>, compare the first 288 moves of the repeating path with the next 288. Only two colour readings differ. The first is at path onset. The second comes 283 moves later, when the head reads 2 on one pass and 0 on the next. Both colours prescribe a left turn. The path continues unchanged, but the full event starts repeating only on the following move. <a href="data/ten/LLLRLLRLLR/window.csv">Compare the recorded events</a></p>
<h2>One extra letter, the same drawing</h2>
<p>Put an extra L in front of <a href="index.html#LLLLRLRRL">LLLLRLRRL</a>. The new rule <a href="#LLLLLRLRRL">LLLLLRLRRL</a> takes 1,772 moves per period, compared with 484 for the shorter word. Both cover the same <a href="shapes/64646b02f4ecc12a4a25.html#comparison">36 edges per spatial repeat</a>. The ten-letter ant travels six cells along each axis per period. The nine-letter ant travels two.</p>
<h2>The physical periods</h2>
<p>Each open circle marks the starting position. The orange dot marks the translated endpoint. North is up. The 14 rules use {len({r['shape_id'] for r in entries})} distinct drawings. Links identify matches to the v1.15.0 index or the nine-letter sheet. An unmatched diagram here carries no priority claim.</p>
<div class="drawing-grid">{''.join(items)}</div>
<p><a href="data/ten/certificates.csv">All certificates and digests</a> · <a href="https://github.com/lcww1/turmite-highway-atlas/blob/v1.16.0/METHODS.md#ten-letter-reports">Reproduction</a> · <a href="nine.html">Nine-letter reports</a></p>"""
    return document("Ten-letter reports", '<a href="coverage.html">Coverage</a><a href="shapes.html">Shapes</a>', body)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true",help="Regenerate ten.html")
    parser.add_argument("--blank",action="store_true",help="Rerun both walkers, about 449 billion moves")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as temp:
        tmp = Path(temp) if args.blank else None
        if tmp:
            compile_walkers(tmp)
        page = verify(tmp)
        if args.write:
            (ROOT/"ten.html").write_text(page)
        assert (ROOT/"ten.html").read_text()==page
    print("14 earlier reports, 6,972 departures, three mirrored cycles and the 812-move volunteer replay checked.")
