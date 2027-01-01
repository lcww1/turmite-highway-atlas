"""Regenerate the open-problem register without changing the frozen cohort."""
import argparse
from collections import Counter
from hashlib import sha256
from html import escape
import json
import re

from atlas_navigation import ROOT, mast, foot
from build_coverage import primitive, csv_text, LOG_WORDS
from coverage_summary import POSITIVE, read
from excursions import CAP_KEYS, conditional, EXPANDING, bounds as excursion_bounds
from page_jump import insert_controls
from short_bounds import observations, ROOTS, SLOW, WORDS, FILE

DATA = ROOT / "data/open-problems"
SITE = "https://lcww1.github.io/turmite-highway-atlas/"
FROZEN = {
    "baseline.csv": "10723e70068810fc7b42bc36e4896146d5b7796a92efc10d6f46faa4e46dcc4d",
    "field-sweep.csv": "ba46910385d62b174cdbd592ec1db65ba674ea59b567a06f0404e38b7023793a",
}
FIELDS = """id rule length primitive_root copies baseline_status current_status field_label
field_moves field_stop field_line followup_outcome followup_moves followup_file followup_line
coverage_url claim_id scan_root scan_clock period_cap onset_plus_period_gt scan_claim_id
age_limsup_ge return_radius_limsup_ge period_factor_ge axis_span_ge diagonal_span_ge return_claim_id
window_radius5 window_radius6 window_radius7 period_min_mod0 period_min_mod2""".split() + ["cap7_"+k for k in CAP_KEYS]


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def index(rows):
    by_word = {r["rule"]: r for r in rows}
    require(len(rows) == len(by_word), "Repeated rule")
    return by_word


def short_rules():
    for name, digest in FROZEN.items():
        require(sha256((DATA / name).read_bytes()).hexdigest() == digest, f"Frozen input changed: {name}")
    baseline = index(read(DATA / "baseline.csv"))
    live = index([r for r in read("data/coverage/rules.csv") if int(r["length"]) <= 8])
    require(baseline.keys() == live.keys() and len(live) == 255, "Missing short literal")
    original = {w for w in baseline if baseline[w]["status"] == "finite"}
    require(len(original) == 157 and len({primitive(w) for w in original}) == 153, "Cohort mismatch")
    require(all(r["status"] not in {"report", "finite"} or w in original for w, r in live.items()),
            "A newly open word is outside the frozen cohort. Review the changed classification.")
    sweep = index([dict(r, line=i) for i, r in enumerate(read(DATA / "field-sweep.csv"), 2)])
    require(set(sweep) == {primitive(w) for w in baseline}, "Field sweep must cover the primitive words")
    follow = {}
    for path in ("data/sweep/observations.csv", "data/sweep/follow-up.csv",
                 "data/sweep/replication.csv", "data/open-problems/phase-runs.csv"):
        for i, r in enumerate(read(path), 2):
            w = r["rule"]
            if w in original and int(r["moves"]) > int(follow.get(w, {}).get("moves", 0)):
                follow[w] = dict(r, file=path, line=i)
    tests = observations()
    limits = excursion_bounds()
    cap7 = conditional()
    for w in ROOTS:
        i, r = tests[w, "deep"]
        require(int(live[w]["historical_depth"]) == int(r["start"]), "Checkpoint depth mismatch")
        if int(r["stop"]) > int(follow.get(w, {}).get("moves", 0)):
            follow[w] = dict(file=FILE, line=i, moves=r["stop"], outcome="finite scan")
    result = []
    for w in sorted(original, key=lambda word: (len(word), word)):
        root = primitive(w)
        field, later = sweep.get(w, {}), follow.get(w, {})
        kind = "deep" if root in ROOTS else "blank"
        scan = tests[root, kind][1] if w in WORDS else {}
        bound = limits[root] if w in WORDS else {}
        status = live[w]["status"]
        obs = "highway" if status in POSITIVE else "excluded" if status == "excluded" else "inventory"
        result.append(dict(
            id="OP-01/" + w, rule=w, length=len(w), primitive_root=root, copies=len(w) // len(root),
            baseline_status=baseline[w]["status"], current_status=status,
            field_label=field.get("final", ""), field_moves=field.get("moves", ""),
            field_stop=field.get("stop", ""), field_line=field.get("line", ""),
            followup_outcome=later.get("outcome", ""), followup_moves=later.get("moves", ""),
            followup_file=later.get("file", ""), followup_line=later.get("line", ""),
            coverage_url=SITE + "coverage.html#" + w, claim_id=f"{w}/{obs}",
            scan_root=root if scan else "", scan_clock=scan.get("stop", ""),
            period_cap=scan.get("period_cap", ""),
            onset_plus_period_gt=int(scan["stop"]) - 128 if scan else "",
            scan_claim_id=f"{w}/{kind}_bound" if scan else "",
            age_limsup_ge=bound.get("age",""), return_radius_limsup_ge=bound.get("radius",""),
            period_factor_ge=bound.get("period_factor",""), axis_span_ge=bound.get("axis_span",""),
            diagonal_span_ge=bound.get("diagonal_span",""),
            **{"cap7_"+k:cap7[k] if root=="LRL" else "" for k in CAP_KEYS},
            window_radius5=280 if root=="LRL" else "",
            window_radius6=105850 if root=="LRL" else "",
            window_radius7=3636021 if root=="LRL" else "",
            period_min_mod0=2*int(bound["period_factor"]) if root in ("LRL","LRLL","LLRRL") else "",
            period_min_mod2=110 if root=="LLRRL" else 3*int(bound["period_factor"]) if root in ("LRL","LRLL") else "",
            return_claim_id=f"{w}/deep_reads" if w in EXPANDING or w in LOG_WORDS else (f"{w}/age_limsup" if bound else "")))
    return result, Counter(r["status"] for r in live.values())


def section(p):
    known = "</p>\n<p>".join(escape(paragraph) for paragraph in p["known"].split("\n\n"))
    sources = " · ".join(f'<a href="{escape(s["href"])}">{escape(s["label"])}</a>' for s in p["sources"])
    return f'''<details class="question" id="{p['id']}">
<summary><span class="number">{p['id']}</span><span>{escape(p['question'])}</span></summary>
<div><p class="meta">{escape(p['topic'])} · {escape(p['status'])} · Reviewed {p['reviewed']} · <a href="#{p['id']}">Permalink</a></p>
<p>{escape(p['scope'])}</p><p><strong>What is known.</strong> {known}</p>
<p><strong>What would settle it.</strong> {escape(p['resolve'])}</p><p>{sources}</p></div></details>'''


def row_html(r):
    w, root = r["rule"], r["primitive_root"]
    root_link = f'<a href="#{root}">{root}</a> × {r["copies"]}' if root != w else root
    obs = r["field_label"] or "none"
    label = r["field_label"].capitalize() or "—"
    moves = f'{int(r["field_moves"]):,}' if r["field_moves"] else "—"
    further = "—"
    if r["followup_moves"]:
        stop = " · site limit" if r["followup_outcome"] == "site limit" else ""
        further = f'<a href="{r["followup_file"]}">{int(r["followup_moves"]):,}</a>{stop}'
    if r["scan_claim_id"]:
        ref = "Return and onset bounds" if w == root else f"Bound via {root}"
        if w == "LLLRR":
            ref = "Unbounded first returns"
        link = f'<a href="#short-bounds" data-bound="{w}">{ref}</a>'
        further = link if further == "—" else further + "<br>" + link
    elif w in LOG_WORDS:
        link = '<a href="coverage-notes.html#paired-crossings">Unbounded first returns</a>'
        further = link if further == "—" else further + "<br>" + link
    resolved = r["current_status"] not in ("finite", "report")
    state = "" if not resolved else ("Excluded" if r["current_status"] == "excluded" else "Highway")
    return f'''<tr id="{w}" data-label="{escape(obs)}" data-copies="{r['copies']}" data-state="{'settled' if resolved else 'open'}">
<th scope="row"><a href="coverage.html#{w}">{w}</a>{' · ' + state if state else ''}</th>
<td data-title="Root">{root_link}</td><td data-title="Original observation">{escape(label)}</td>
<td data-title="Original moves">{moves}</td><td data-title="Follow-up moves">{further}</td></tr>'''


def chart(counts):
    groups = [("Highways", sum(counts[k] for k in POSITIVE)), ("Excluded", counts["excluded"]),
              ("Open", counts["finite"] + counts["report"])]
    total = sum(counts.values())
    require(sum(v for _, v in groups) == total, "Unknown ledger status")
    bars = "".join(f'<span style="flex:{v}"></span>' for _, v in groups)
    legend = "".join(f"<li><b>{v}</b> {key}</li>" for key, v in groups)
    return f'''<figure class="distribution"><figcaption>{total} L-first words through eight letters</figcaption>
<div class="bar" aria-hidden="true">{bars}</div><ul>{legend}</ul>
<a href="coverage.html#by-length">All lengths and evidence types →</a></figure>'''


def markdown(problems, rows, summary):
    def source_url(href):
        if href.startswith("#"):
            return SITE + "open-problems.html" + href
        if href.partition("#")[0].endswith(".html") and "://" not in href:
            return SITE + href
        return href

    lines = ["# Open problems", "", f"[Interactive register]({SITE}open-problems.html) · "
             "[Short-rule CSV](data/open-problems/short-rules.csv) · "
             f"[Onset calculator]({SITE}open-problems.html#short-bounds) · "
             "[Questions and references](data/open-problems/problems.json) · "
             "[Data and update policy](data/open-problems/)", "",
             summary, "", "Status reflects the cited research at each review date. "
             "A finite observation describes a particular run.", "",
             "| Problem | Question | Progress |", "|---|---|---|"]
    for p in problems:
        lines.append(f"| [{p['id']}]({SITE}open-problems.html#{p['id']}) | {p['question']} | {p['progress']} |")
    lines.append("")
    for p in problems:
        lines.extend([f"## {p['id']} · {p['question']}", "",
                      f"**{p['status']}** · Reviewed {p['reviewed']} · [Permalink]({SITE}open-problems.html#{p['id']})", "",
                      p["scope"], "", p["known"], "", p["resolve"], "",
                      " · ".join(f'[{s["label"]}]({source_url(s["href"])})' for s in p["sources"]), ""])
    lines.extend(["## Short rules", "", "Select a word to inspect the live coverage record. "
                  "The four exact repetitions retain their own initial phases and literal lengths. "
                  "The [CSV](data/open-problems/short-rules.csv) gives the primitive roots and observed clocks.", ""])
    for n in sorted({r["length"] for r in rows}):
        group = [r for r in rows if r["length"] == n]
        open_count = sum(r["current_status"] in ("finite", "report") for r in group)
        lines += [f"### {n} letters · {open_count} open of {len(group)} original words", "",
                  " · ".join(f'[{r["rule"]}]({r["coverage_url"]})' +
                             ("" if r["current_status"] in ("finite", "report") else
                              " (excluded)" if r["current_status"] == "excluded" else " (highway)") for r in group), ""]
    lines.extend(["[How to record progress](" + SITE + "open-problems.html#evidence)", ""])
    return "\n".join(lines)


def products():
    rows, counts = short_rules()
    problems = json.loads((DATA / "problems.json").read_text())
    ids = {p["id"] for p in problems}
    require(len(ids) == len(problems) and "OP-01" in ids and all(re.fullmatch(r"OP-\d+", x) for x in ids),
            "Expected unique, stable problem identifiers")
    active = [r for r in rows if r["current_status"] in ("finite", "report")]
    formed = len({r["primitive_root"] for r in rows})
    summary = f"The {len(rows)} spellings in the original register represent {formed} primitive roots."
    if len(active) != len(rows):
        roots = len({r["primitive_root"] for r in active})
        summary += f" The current ledger leaves {len(active)} spellings open, representing {roots} primitive roots."
    options_by_rule = {r["rule"]: r for r in rows if r["scan_claim_id"]}
    limits = excursion_bounds()
    bounds = "".join(f'<option value="{w}" data-limit="{options_by_rule[w]["onset_plus_period_gt"]}" '
                     f'data-min0="{options_by_rule[w]["period_min_mod0"]}" data-min2="{options_by_rule[w]["period_min_mod2"]}" '
                     f'data-cap-seven="{options_by_rule[w]["cap7_period_factor"]}" '
                     f'data-prefix="{options_by_rule[w]["cap7_excess_prefix"]}" data-window="{options_by_rule[w]["cap7_renewal_window"]}" '
                     f'data-stock="{options_by_rule[w]["cap7_last_entry_sites"]}" data-short="{options_by_rule[w]["cap7_short_per_13_min"]}" '
                                          f'data-long="{options_by_rule[w]["cap7_long_per_column_max"]}" '
                     f'data-pair-life="{options_by_rule[w]["cap7_pair_max_lifetime"]}" '
                     f'data-both="{options_by_rule[w]["cap7_stock16_short2_per_13_min"]}" '
                     f'data-exact-two="{options_by_rule[w]["cap7_stock16_at_floor_exact2_per_13_min"]}" '
                     f'data-radius="{options_by_rule[w]["return_radius_limsup_ge"]}" '
                     f'data-factor="{options_by_rule[w]["period_factor_ge"]}" data-age="{options_by_rule[w]["age_limsup_ge"]}" '
                     f'data-diagonal="{options_by_rule[w]["diagonal_span_ge"]}" data-band="{limits[options_by_rule[w]["primitive_root"]]["age_slice"]}" '
                     f'data-cap="{options_by_rule[w]["period_cap"]}" data-root="{options_by_rule[w]["primitive_root"]}">{w}</option>'
                     for w in WORDS)
    lengths = Counter(r["length"] for r in rows)
    choices = [(0, len(rows)), *sorted(lengths.items())]
    buttons = "".join(f'<button type="button" data-length="{n}" aria-pressed="{str(n == 0).lower()}">'
                      f'{n or "All"} <span>({v})</span></button>' for n, v in choices)
    labels = sorted({r["field_label"] for r in rows if r["field_label"]})
    options = "".join(f'<option value="{escape(k)}">{escape(k.capitalize())}</option>' for k in labels)
    body = (ROOT / "tools/open-problems-template.html").read_text()
    values = {"MAST": mast("Open problems"), "FOOT": foot(), "DATE": (ROOT / "data/coverage/edition-date.txt").read_text().strip(),
              "BOUNDS": bounds, "BREAKDOWN": chart(counts), "SUMMARY": summary, "LABELS": options, "LENGTHS": buttons,
              "ROWS": "\n".join(map(row_html, rows)), "QUESTIONS": "\n".join(map(section, problems))}
    for key, value in values.items():
        marker = "<!-- " + key + " -->"
        require(body.count(marker) == 1, key)
        body = body.replace(marker, value)
    cut_rows = [{k: v for k, v in r.items() if k != "line"} for r in limits.values()]
    return {"data/open-problems/short-rules.csv": csv_text(FIELDS, rows),
            "data/open-problems/return-bounds.csv": csv_text(list(cut_rows[0]), cut_rows),
            "open-problems.html": insert_controls(body),
            "OPEN_PROBLEMS.md": markdown(problems, rows, summary)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    for name, content in products().items():
        target = ROOT / name
        if args.check:
            require(target.read_bytes() == content.encode(), "Stale register file " + name)
        else:
            target.write_bytes(content.encode())
    print("Verified open questions and the 157-word cohort.")
