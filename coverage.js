"use strict";

const get = id => document.getElementById(id);
const fmt = value => Number(value).toLocaleString("en-GB");
const groups = new Map();
const loading = new Map();
const statusColumn = coverageFields.indexOf("status");
const evidencePath = "data/coverage/evidence/";
const fieldSource = "https://github.com/lcww1/turmite-field-atlas/blob/11ff557aebfa260874ea5ba09239b58dd495a013/data/";
let page = 0;
let browseVersion = 0;
let lookupVersion = 0;
const pageSize = 24;
const updatePager = pageJump(index => {
    page = index;
    browse(true);
});

function coverageChunk(length, rows) {
    groups.set(length, rows);
}

function loadLength(length) {
    if (groups.has(length)) return Promise.resolve(groups.get(length));
    if (!loading.has(length)) {
        const pending = new Promise((resolve, reject) => {
            const script = document.createElement("script");
            script.src = "data/coverage/browser/" + String(length).padStart(2, "0") + ".js?v=homing-equality";
            script.onload = () => groups.has(length) ? resolve(groups.get(length)) : reject(Error("Missing rule table"));
            script.onerror = () => reject(Error("The rule table could not be loaded."));
            document.head.append(script);
        });
        loading.set(length, pending);
        pending.catch(() => loading.delete(length));
    }
    return loading.get(length);
}

function element(tag, ...contents) {
    const node = document.createElement(tag);
    node.append(...contents);
    return node;
}

function link(href, text) {
    const a = element("a", text);
    a.href = href;
    return a;
}

function option(value, label) {
    const o = element("option", label);
    o.value = value;
    return o;
}

async function browse(jumped = false) {
    const version = ++browseVersion;
    const length = Number(get("length").value);
    const status = get("status").value;
    if (!groups.has(length)) updatePager(0, 0);
    try {
        const rows = await loadLength(length);
        if (version !== browseVersion) return;
        const matches = status ? rows.filter(row => row[statusColumn] === status) : rows;
        page = updatePager(page, Math.ceil(matches.length / pageSize));
        const start = page * pageSize;
        const shown = matches.slice(start, start + pageSize);
        get("results-count").textContent = matches.length
            ? fmt(start + 1) + "–" + fmt(start + shown.length) + " of " + fmt(matches.length) + " rules"
            : "No rules at this length have the selected evidence.";
        get("results").replaceChildren(...shown.map(row => element("li",
            link("#" + row[0], row[0]), element("small", coverageLabels[row[statusColumn]]))));
        if (jumped) {
            get("results-count").focus({preventScroll: true});
            get("results-count").scrollIntoView({behavior: "instant", block: "start"});
        }
    } catch (error) {
        if (version !== browseVersion) return;
        get("results").replaceChildren();
        get("results-count").textContent = error.message + " The full CSV is available above.";
        updatePager(0, 0);
    }
}

function renderRecord(r) {
    const record = get("record");
    record.hidden = false;
    const evidence = element("ul");
    const cite = (...items) => evidence.append(element("li", ...items));
    record.replaceChildren(element("h3", r.rule), element("strong", coverageLabels[r.status]));
    if (r.period) {
        const drift = r.dx === "" ? "" : " · displacement (" + r.dx + ", " + r.dy + ")";
        record.append(element("p", (r.status === "report" ? "Reported period " : "Period ")
            + fmt(r.period) + " moves" + drift + "."));
    }
    const shortProof = {LLLRR: "mirror", LRLRRR: "sweeper", LLLLLRLL: "squares", LLLLRLLL: "squares",
        LRRRLLLR: "squares", LLRRLRLL: "west"}[r.proof_basis];
    const logProof = logarithmicWords.has(r.rule);
    const logExclusion = r.exclusion === "logarithmic radius (Lean)";
    if ((r.status === "finite" || shortProof || logExclusion) && r.rule.length <= 8)
        cite(link("open-problems.html#" + r.rule, "Find this spelling in the short-rule register"));
    if (["LRL","LRR","LRLL","LRRR","LRLLRL","LRRLRR","LRLLLRLL","LRRRLRRR",
        "LLRRL","LLRRR","LRRLL","LRRRL"].includes(r.rule))
        cite(link("open-problems.html?bound=" + r.rule + "#short-bounds", "Check returns, displacement and onset"),
            " · Lean checks onset plus period above 65,536. Larger bounds rely on finite scans.");
    if (["LRL","LRLLRL"].includes(r.rule))
        cite(link("https://github.com/lcww1/turmite-field-atlas/tree/75aff53b9795bb621ce105aba3042bdce81aaa0a/data/short-sweep/induction", "LRL first-return windows"),
             " · ", link("https://github.com/lcww1/turmite-lean/tree/65f63b42cd2a2a8880ad1e19f5f827fa7ec637d3/studies/radius-induction", "Kernel proof of the radius-four bound"));
    if (["LLLLLRLL","LLLLRLLL","LRRRLLLR","LLRRLRLL"].includes(r.rule))
        cite(link("https://github.com/lcww1/turmite-lean/tree/ab58e739d766bbda5ca7f40041e936fc698af038/studies/return-excursions#four-blank-walks-with-unbounded-ages",
                  "Lean proof of unbounded first-return radii and memory ages"));
    if (r.status === "atlas") cite(link("index.html#" + r.rule, "Illustrated atlas record and exact onsets"));
    if (r.roster_line) cite(link("https://github.com/lcww1/turmite-highway-atlas/tree/main/data/coverage/proofs", "Source tables and verification scope"),
        " · ", link("https://github.com/lcww1/turmite-lean/tree/e9352f3a74b5a93beb9fddc16df1a159bd3a9af3/studies/coverage", "Selected Lean proofs"));
    if (r.rule === "LRRLRLLR") cite(link("https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/exit",
        "Conditional continuation in Lean"), " · The approach from blank was simulated.");
    cite(link("https://github.com/lcww1/turmite-highway-atlas/blob/main/VERIFICATION.md#look-up-a-claim", "Look up the evidence for " + r.rule));
    if (coverageRefs.field[r.rule]) {
        const [line, path, pose, full] = coverageRefs.field[r.rule];
        cite(link("https://github.com/lcww1/turmite-field-atlas/blob/418d722c3c4c8c0fc264b9e171241bf27ced81c0/data/short-sweep/highways.csv#L"+line, "Field Atlas propagation check"),
             " · path onset " + fmt(path) + ", heading " + fmt(pose) + ", full event " + fmt(full) + ". ",
             link(evidencePath + "field-highways.csv", "Offline record, line " + line));
    }
    if (r.proof_basis && r.proof_basis !== r.rule)
        cite("The same turn sequence repeats at every cell. ", link("#" + r.proof_basis, "Proof for " + r.proof_basis));
    if (r.equivalent_report) cite("Report for a repeated spelling. ", link("#" + r.equivalent_report, r.equivalent_report));
    for (const key of ["mc_certificate_line", "mc_report_line"]) {
        if (!r[key]) continue;
        const [path, line, kind, clock] = coverageRefs.mc[r[key]];
        const label = kind === "forward_footprint" ? "Forward-footprint certificate at move " + fmt(clock)
            : kind === "rectangle" ? "Rectangle certificate at move " + fmt(clock)
            : kind === "conf" ? "Census confirmation" : "Larger-board replay";
        cite(link(coverageRefs.source[path] + "#L" + line, "McNamara · " + label),
            " · ", link(evidencePath + "mcnamara.csv", "offline evidence, line " + fmt(r[key])));
    }
    if (r.replay_ref) {
        const [file, line] = r.replay_ref.split(":");
        if (file === "sweep/advance/blank.csv") {
            cite(link("sweep-results.html#prefix", "Period 232 and the first onsets"), " · ",
                 link("data/sweep/advance/LLRLRRLLLLLLLLLR.proof", "Ray certificate"), " · ",
                 link("https://github.com/lcww1/turmite-field-atlas/blob/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/prefix/source/certificate.cpp", "Independent checker"));
        } else if (["nine", "ten", "eleven", "thirteen", "fourteen", "fifteen", "sixteen", "sweep"].some(sheet => file === sheet + "/certificates.csv")) {
            cite(link(file.split("/")[0] + ".html#" + r.rule, "Exact onsets and physical trace"),
                 " · ", link("data/" + file, "Replay certificate"), ", line " + fmt(line) + ".");
        } else cite(link("data/shape-review/" + file, "Certified blank-start turns (CSV.gz)"), ", line " + fmt(line) + ".");
    }
    if (r.historical_report_line) cite(coverageRefs.history[r.historical_report_line] + ". ",
        link(evidencePath + "historical-reports.csv", "Retained detector log digest"));
    if (r.exclusion) {
        if (logProof) {
            const study = "https://github.com/lcww1/turmite-lean/tree/" + logarithmicRevision + "/studies/logarithmic";
            cite(link(study, "Lean proofs for 167 blank starts"),
                 " · Θ(log T) maximum distance and arbitrarily long and wide first returns. ",
                 link("coverage-notes.html#paired-crossings", "Scope and credits"));
            cite(link("https://github.com/lcww1/turmite-lean/tree/" + delayedRevision + "/studies/delayed",
                      "Every valid finite seed and starting pose"),
                 " · The same growth order and return conclusions hold at every length in this family and its reflection. The upper bound allows a seed-dependent constant. ",
                 link("coverage-notes.html#delayed-clocks", "Family and phase"));
        }
        if (shortProof) {
            const root = "https://github.com/lcww1/turmite-lean/tree/daa78c05a96bcf2d696c5e1974a9f35bafd7d0d2/studies/short-exclusions/";
            if (shortProof === "mirror") {
                cite(link("https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660", "Josh Miller (Wander) · RRRLL finite-start theorem"), " · ",
                     link("https://github.com/lcww1/turmite-lean/tree/9b4d631c229ab18913abc1131300162fc13b6da5/studies/lllrr", "Liam Welsh · Lean reflection and return proofs"));
                cite("The maximum distance grows as Θ(log T). No nonzero translation can persist. ",
                     link("coverage-notes.html#lllrr-proof", "Proof scope and credits"));
                if (r.rule === "LLLRR")
                    cite(link("open-problems.html?bound=LLLRR#short-bounds", "Arbitrarily long and wide first returns"));
            } else if (shortProof === "sweeper")
                cite(link("https://github.com/lcww1/turmite-field-atlas/tree/248f9e86d25cbeaa4a79e2341a9abdb4e4a0240b/data/short-sweep/exclusions",
                    "Blank replay to move 12,676,478,447"), " · ",
                    link(root + shortProof, "Lean continuation assuming that entrance"));
            else cite(link(root + shortProof, "Lean proof from blank for " + r.proof_basis));
            if (r.rule !== r.proof_basis) cite("Exact repetition preserves the path of ", link("#" + r.proof_basis, r.proof_basis), ".");
        } else if (equalityWords.includes(r.rule)) {
            const proof = "https://github.com/lcww1/turmite-lean/tree/" + equalityRevision + "/studies/face-parity/equality";
            cite("At θ = 1, the extension of ", link("https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd", "Josh Miller’s room argument"),
                 " gives 3M(M − 1) ≤ 4T for the greatest room distance M through move T. ",
                 "This square-root bound rules out nonzero drift. ",
                 link(proof, "Lean proof for the Atlas walker"), " · ",
                 link("coverage-notes.html#homing-equality", "Words, conventions and credits"));
        } else if (homingRates[r.rule]) {
            const proof = "https://github.com/lcww1/turmite-lean/tree/" + homingRevision + "/studies/face-parity/atlas";
            cite(link("https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd", "Josh Miller’s Homing Ants"),
                 " bounds the maximum room distance logarithmically with θ = " + homingRates[r.rule]
                 + ". A nonzero translating path would grow at least linearly. ",
                 link(proof, "Lean proof for the Atlas walker"), " · ",
                 link("coverage-notes.html#homing", "Words, conventions and credits"));
        } else if (faceRates[r.rule]) {
            const proof = "https://github.com/lcww1/turmite-lean/tree/" + faceRevision + "/studies/face-parity";
            cite("The ant occupies its starting room for at least 1/" + faceRates[r.rule]
                + " of every nonempty prefix. This excludes nonzero drift even for positions alone. ",
                link(proof, "Lean proof and mirror"), " · ",
                link("coverage-notes.html#face-parity", "Counting convention and credits"));
        } else if (logExclusion) cite("Logarithmic growth rules out every nonzero translating tail.");
        else if (r.rule === "LRRRRRRLLLLLRRLR") {
            const study = "https://github.com/lcww1/turmite-lean/tree/" + edgeRevision + "/studies/four-edges";
            cite(link(study, "Four-sided expansion from blank"),
                 " · Compiled Lean checked 99,999,040,109 moves. The kernel proves the continuation assuming that result. ",
                 link("coverage-notes.html#four-edges", "Evidence and scope"));
        }
        else if (r.exclusion === "four-cell square") cite("Every departure turns left. The head circles four cells forever.");
        else if (r.exclusion === "even cyclic runs") cite("Even cyclic runs force arbitrarily late returns to the starting cell. ",
            link("https://arxiv.org/html/math/9501233", "Gale, Propp, Sutherland and Troubetzkoy, §§4–5"));
        else if (r.exclusion === "expanding triangle (Lean)" || r.exclusion === "expanding path (integer schedule)") {
            cite(link("sweep-results.html#prefix", "Verified expanding path from blank"), " · ",
                 link("https://github.com/lcww1/turmite-field-atlas/blob/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/prefix/output/polygons/" + r.proof_basis + ".json", "Schedule"),
                 " · ", link("https://github.com/lcww1/turmite-field-atlas/blob/4cd95bac23cceff39930fbfdaf13c739da95187b/data/short-sweep/prefix/source/verify_poly.py", "Integer checker"));
            if (r.proof_basis === "LLRLRRLLL") cite(link("https://github.com/lcww1/turmite-lean/tree/c4ed13bae311e7c92715c306a3c8eda235ba4492/studies/short-sweep/advance/triangle", "Lean proof of the triangle and both limits"));
        } else if (r.exclusion === "expanding square (strip induction)")
            cite(link("sweep.html#squares", "Expanding square · " + r.proof_basis),
                 ["LRLLLLLLLLRL", "LRLLLLLLLLLLLLRL", "LLLRLLLLLLLLLR", "LLLRLLLLLLLLLLR"].includes(r.proof_basis)
                    ? " · Lean proof from blank, including the infinite continuation."
                    : " · computer-assisted induction, finite trace and proof links.");
        else cite("Certified " + r.exclusion + ". ", link(evidencePath + "non-highway-roster.csv",
            "Proof roster, line " + fmt(r.roster_line)));
    }
    const mapStatus = r.volunteer_id > 1 ? "highway ID " + fmt(r.volunteer_id)
        : r.volunteer_id === 1 ? "escape flag, period unassigned" : "no period assigned";
    cite(link("https://langtonsant.es/db/rules?data%5B1%5D%5B0%5D=" + r.volunteer_number + "&fields=895",
        "Langton’s Ant Project rule " + fmt(r.volunteer_number)), " · " + mapStatus + " in the frozen maps. ",
        link(evidencePath + "assignments.csv", "Dated assignments"));
    record.append(evidence, element("h4", "Recorded physical moves"));
    let field = "blank-start-100000.csv";
    if (r.rule === "LLRR") field = "llrr-mirrored-lap/lap.json";
    if (r.rule === "LLLLRRRR") field = "long-run-checkpoints.json";
    if (r.field_endpoint === 300000000000000) field = "300t/field.json";
    const clocks = element("ul", element("li", link(fieldSource + field, "Field Atlas endpoint"),
        " · " + fmt(r.field_endpoint) + (r.rule === "LLLLRRRR" ? " (theorem-based footprint transfer)." : ".")));
    if (coverageRefs.sweep[r.rule]) {
        const [moves, study, outcome] = coverageRefs.sweep[r.rule];
        const page = study === "trillion" ? "trillion/#unexpected" :
                     study === "depth" ? "two-trillion/#depth" : "two-trillion/#families";
        const names = {trillion:"One trillion", depth:"Two trillion", panel:"Family panel", repair:"Board repair"};
        clocks.append(element("li", link("https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/" + page,
            names[study]), " · " + fmt(moves) + " physical moves · " + outcome + ". ",
            link("data/sweep/observations.csv", "Observation table")));
    }
    for (const [moves, kind, outcome, source] of coverageRefs.followup[r.rule] || []) {
        const [title, page] = {
            depth: ["Compact follow-up", "?rule=" + r.rule + "#depth-lab"],
            census: ["Starting-colour census", "#census"],
            delay: ["Extended wait", "#census"],
            squares: ["Square checkpoint", "#squares"]
        }[kind];
        clocks.append(element("li", link("https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/eight-trillion/" + page, title),
            " · " + fmt(moves) + " physical moves · " + outcome + ". ",
            link("https://github.com/lcww1/turmite-field-atlas/blob/76131091b5aac8055859e7e30ff68fbef38f8d1f/data/short-sweep/eight-trillion/" + source, "Source row")));
    }
    if (coverageRefs.replication[r.rule]) {
        const [moves, study, outcome, source] = coverageRefs.replication[r.rule];
        const reserved = study === "reserve";
        const place = reserved ? (r.rule === "LRRLRLLR" ? "exit" : r.rule) : "growth";
        clocks.append(element("li", link("https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/replication/#" + place,
            reserved ? "Held-back phase" : "Gap-four test"), " · " + fmt(moves) + " physical moves · " + outcome + ". ",
            link("https://github.com/lcww1/turmite-field-atlas/blob/903c2f787572c5910269fe02a933e511c33c0910/data/short-sweep/replication/" + source, "Source row")));
        if (r.rule === "LRLRLRRL") clocks.append(element("li", link("https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/replication/#limit",
            "Separate continuation to 8,000,000,000,000 moves"), " · 2,005,039,921 sites, outside the primary score."));
    }
    if (r.primary_phase2 || r.primary_phase3) clocks.append(element("li",
        link(evidencePath + "search-clocks.csv", "Deep survey"), " · phase 1–2 reached " + fmt(r.primary_phase2)
        + (r.primary_phase3 ? ", phase 3 reached " + fmt(r.primary_phase3) : "") + ". Phase 1–2 ledger status: " + r.primary_status.replaceAll("_", " ") + ". Usual period ceiling 4,096."));
    if (r.wide_windows) {
        const details = element("details", element("summary", fmt(r.wide_windows) + " extended-period windows"));
        const windows = element("ul");
        for (const [phase, first, last, cap] of coverageRefs.windows[r.rule]) {
            windows.append(element("li", phase + " · primed from " + fmt(first) + " through " + fmt(last) + " · ceiling " + fmt(cap)));
        }
        details.append(windows);
        clocks.append(element("li", details));
    }
    if (coverageRefs.gpu[r.rule]) {
        const [moves, file] = coverageRefs.gpu[r.rule];
        clocks.append(element("li", link("data/frontier/"+file+".csv","GPU search · "+(file==="pilot"?"pilot":"follow-up")),
            " · reached " + fmt(moves) + " physical moves."));
    }
    if (coverageRefs.tenBillion[r.rule]) {
        const [moves, source] = coverageRefs.tenBillion[r.rule];
        const method = {gpu:"GPU", wide:"wide CPU replay", sparse:"sparse CPU replay"}[source];
        clocks.append(element("li", link("data/frontier/ten-billion.csv", "Ten-billion-move search"),
            " · " + fmt(moves) + " physical moves (" + method + ")."));
    }
    if (coverageRefs.hundredBillion[r.rule]) {
        const [moves, source] = coverageRefs.hundredBillion[r.rule];
        const method = source === "sparse" ? "sparse CPU replay" : "Metal GPU";
        clocks.append(element("li", link("data/frontier/hundred-billion.csv", "100-billion-move search"),
            " · " + fmt(moves) + " physical moves (" + method + ")."));
    }
    if (coverageRefs.frontier[r.rule]) {
        const [path, pose, full] = coverageRefs.frontier[r.rule];
        cite(link("frontier.html#"+r.rule,"Frontier highway")," · position " + fmt(path) +
            ", pose " + fmt(pose) + ", full event " + fmt(full) + ". ",
            link("data/frontier/lean/Cases/"+r.rule+".lean","Lean propagation given the measured entrance"));
    }
    if (r.frontier_depth) clocks.append(element("li", link(fieldSource + "late-highways/survey.csv", "East-frontier search"),
        " · " + fmt(r.frontier_depth) + "."));
    for (const [k, label] of [["mc_sweep", "100-million budget"], ["mc_1b", "billion-move rerun"],
                              ["mc_long", "long sweeps"], ["mc_recheck", "larger-board rechecks"]]) {
        if (r[k]) clocks.append(element("li", link(evidencePath + "mcnamara.csv", "McNamara · " + label),
            " · reached " + fmt(r[k]) + "."));
    }
    if (r.historical_depth) clocks.append(element("li", "Retained historical scalar log · " + fmt(r.historical_depth)
        + ". Detector settings and executable provenance are uncertain."));
    record.append(clocks, element("p", link("coverage-notes.html#search-horizons", "How to read the clocks and detector limits")));
}

async function lookup(word) {
    const version = ++lookupVersion;
    get("word").value = word;
    get("feedback").textContent = "";
    get("record").hidden = true;
    if (!/^L[LR]{0,15}$/.test(word)) {
        get("feedback").textContent = "Enter 1–16 L/R letters starting with L. The first letter fixes the blank phase.";
        return;
    }
    try {
        const rows = await loadLength(word.length);
        if (version !== lookupVersion) return;
        const row = rows.find(item => item[0] === word);
        renderRecord(Object.fromEntries(coverageFields.map((key, i) => [key, row[i]])));
        get("record").scrollIntoView({block: "start", behavior: "instant"});
    } catch (error) {
        if (version === lookupVersion) get("feedback").textContent = "Could not load this record. Use the full CSV above.";
    }
}

function openHash() {
    if (["#lookup", "#by-length", "#main", "#browse-rules"].includes(location.hash)) return;
    if (location.hash.length > 1) lookup(location.hash.slice(1).toUpperCase());
    else { ++lookupVersion; get("record").hidden = true; get("feedback").textContent = ""; get("word").value = ""; }
}

for (let n = 1; n <= 16; ++n) get("length").append(option(n, n));
get("length").value = 8;
get("status").append(option("", "All evidence"));
for (const [key, label] of Object.entries(coverageLabels)) get("status").append(option(key, label));
for (const id of ["length", "status"]) get(id).addEventListener("change", () => { page = 0; browse(); });
get("rule-form").addEventListener("submit", event => {
    event.preventDefault();
    const word = get("word").value.trim().toUpperCase();
    if (!/^L[LR]{0,15}$/.test(word) || location.hash === "#" + word) lookup(word);
    else location.hash = word;
});
get("results").addEventListener("click", event => {
    const target = event.target.closest("a");
    if (target && target.hash === location.hash) lookup(target.hash.slice(1));
});
window.addEventListener("hashchange", openHash);
get("jump").hidden = get("explorer").hidden = false;
openHash();
browse();
