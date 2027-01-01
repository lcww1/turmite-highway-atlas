"use strict";

const byId = id => document.getElementById(id);
const words = [...document.querySelectorAll(".register-table tbody tr")];
const lengths = [...document.querySelectorAll("button[data-length]")];
const pageSize = 24;
let lengthFilter = 0;
const setPage = pageJump(index => {
    render(index);
    byId("total").focus({preventScroll: true});
    byId("total").scrollIntoView({behavior: "instant", block: "start"});
});

function render(index = 0) {
    const query = byId("query").value.trim().toUpperCase();
    const spelling = byId("spelling").value;
    const label = byId("label").value;
    const state = byId("state").value;
    const matches = words.filter(row =>
        (!state || row.dataset.state === state) &&
        (!lengthFilter || row.id.length === lengthFilter) &&
        row.id.includes(query) &&
        (!spelling || (row.dataset.copies === "1") === (spelling === "primitive")) &&
        (!label || row.dataset.label === label));
    const start = setPage(index, Math.ceil(matches.length / pageSize)) * pageSize;
    const visible = new Set(matches.slice(start, start + pageSize));
    for (const row of words) row.hidden = !visible.has(row);
    byId("total").textContent = matches.length
        ? (start + 1) + "–" + (start + visible.size) + " of " + matches.length +
          (matches.length === 1 ? " spelling" : " spellings")
        : "No matching words. Try a shorter query or clear the filters.";
    document.querySelector(".register-table").hidden = !matches.length;
    for (const button of lengths)
        button.setAttribute("aria-pressed", Number(button.dataset.length) === lengthFilter);
}

function reset() {
    lengthFilter = 0;
    for (const id of ["query", "spelling", "label", "state"]) byId(id).value = "";
}

function followLink() {
    const id = location.hash.slice(1);
    const target = id && byId(id);
    if (!target) return;
    if (target.matches("details.question")) target.open = true;
    else if (words.includes(target)) {
        reset();
        render(Math.floor(words.indexOf(target) / pageSize));
        target.querySelector("a").focus({preventScroll: true});
    } else return;
    target.scrollIntoView({block: "center", behavior: "instant"});
}

for (const button of lengths) {
    button.addEventListener("click", () => {
        lengthFilter = Number(button.dataset.length);
        render();
    });
}
for (const id of ["query", "spelling", "label", "state"])
    byId(id).addEventListener(id === "query" ? "input" : "change", () => render());
byId("clear").addEventListener("click", () => {
    reset();
    render();
    byId("query").focus();
});
byId("filters").hidden = false;
document.addEventListener("click", event => {
    const link = event.target.closest("a[href^='#']");
    if (link && location.hash === link.hash) followLink();
});
window.addEventListener("hashchange", followLink);
render();
followLink();

const boundWord = byId("bound-word");
const boundPeriod = byId("bound-period");
function updateBound() {
    const option = boundWord.selectedOptions[0];
    const field = boundPeriod.value.trim();
    const p = Number(field);
    const format = n => n.toLocaleString("en-GB");
    let answer;
    if (!/^[0-9]+$/.test(field) || !Number.isSafeInteger(p) || p <= 0) {
        answer = "Enter a positive whole number of moves.";
    } else if (p % 2) {
        answer = "An odd period is impossible. The move axis alternates at every step.";
    } else if (p > Number(option.dataset.cap)) {
        answer = "This period is outside the tested range. Try at most " + format(Number(option.dataset.cap)) + ".";
    } else {
        const limit = Number(option.dataset.limit);
        const root = option.dataset.root;
        const source = option.value === root ? "" : " via " + root;
        answer = option.value + source + " could start no earlier than move " + format(limit - p + 1) +
            " for this period. " + (limit > Number(option.dataset.cap) ? "Checkpoint continuation." : "Blank replay.");
    }
    const {factor, age, band, diagonal, root} = option.dataset;
    const valid = /^[0-9]+$/.test(field) && Number.isSafeInteger(p) && p > 0 && p % 2 === 0;
    let speed = "Each unit of displacement along either axis needs at least " + factor + " moves per period.";
    const limit = Math.floor(p / factor);
    const parity = (p / 2) % 2;
    const drift = limit % 2 === parity ? limit : limit - 1;
    if (valid && p < Number(factor)) {
        speed = "A nonzero displacement needs at least " + factor + " moves. This period is impossible.";
        answer = "No onset can work for a period of " + format(p) + " moves.";
    } else if (valid && parity && p < Number(option.dataset.min2)) {
        answer = "No onset can work for a period of " + format(p) + " moves.";
        speed += root === "LLRRL"
            ? " At 106 moves the only possible drift would be a unit diagonal, excluded by the diagonal span bound."
            : " Both components would have to be ±1. That diagonal displacement is impossible for " + root + ".";
    } else if (valid) {
        if (drift === 0) {
            answer = "No onset can work for a period of " + format(p) + " moves.";
            speed += " Both components must be even, so the only possible displacement is zero.";
        } else {
            speed += " At this period neither component can exceed " + format(drift) + " in magnitude. Both must be " +
                (parity ? "odd." : "even.");
        }
    }
    if (option.dataset.min0)
        speed += " The period must be at least " + option.dataset.min0 + " moves for a multiple of four and " +
            option.dataset.min2 + " for an even period with remainder two.";
    byId("speed-limit").textContent = speed;
    byId("return-limit").textContent = option.value + " has infinitely many nonzero reads at least " + age +
        " moves old, with one forced before crossing each fresh band of " + band + " columns. " +
        (root === "LRL" ? "Every 280 moves contain a nonzero read after a trip of radius at least five. " +
            "Every 105,850 moves contain one of radius at least six. " +
            "Every 3,636,021 moves contain one of radius at least seven. " +
            "Each fresh band of 16 columns crossed also forces a radius-seven return or wider. " :
            "Infinitely many trips also leave a 7 × 7 square and return. ") +
        "The age and radius bounds may use different trips. " +
        "A diagonal tail would need a transverse span of at least " + diagonal + " in x + y or x − y.";
    const capFactor = Number(option.dataset.capSeven);
    byId("cap-seven").hidden = !capFactor;
    let capText = "";
    if (capFactor) {
        capText = "A translating tail would need at least " + capFactor + " moves per column of net drift. " +
            "Each distant last crossing would need at least " + option.dataset.stock + " active sites. " +
            "At most " + option.dataset.long + " writes per column can last five or more crossings. " +
            "On average, at least " + option.dataset.short + " per " + option.dataset.prefix +
            " columns must be used within four crossings. Every " + option.dataset.window +
            " gaps include one supplying eight or more. Every pair of gaps must use a write lasting at most " +
            option.dataset.pairLife + " crossings. If stock stays at 16, at least " + option.dataset.both +
            " per 13 columns must last one or two crossings on average. If the total rate is also exactly 92 per 13, " +
            "at least " + option.dataset.exactTwo + " per 13 must last exactly two.";
        if (valid && drift >= (parity ? 3 : 2)) {
            const max = Math.floor(p / capFactor);
            const allowed = max % 2 === parity ? max : max - 1;
            capText += allowed < (parity ? 3 : 2)
                ? " A period of " + format(p) + " would therefore force a nonzero return of radius at least eight in every sufficiently late period."
                : " With this cap and period, the magnitude of each drift component could be at most " + format(allowed) + ".";
        }
    }
    byId("cap-seven-result").textContent = capText;
    byId("trip-link").href = "https://lcww1.github.io/turmite-field-atlas/studies/short-sweep/returns/#" + root;
    byId("trip-link").textContent = "Explore a first return for " + root;
    if (root === "LLLRR") {
        answer = "No onset can work for LLLRR at any positive period. Lean excludes every nonzero drift.";
        byId("speed-limit").textContent = "The greatest distance from the start grows as Θ(log T). " +
            "The earlier period scan is superseded by the proof.";
        byId("return-limit").textContent = "Arbitrarily late first returns can exceed any chosen age and radius " +
            "together and end on a nonzero read. The base can avoid any finite set of sites.";
        byId("trip-link").href = "coverage-notes.html#lllrr-proof";
        byId("trip-link").textContent = "LLLRR proof and credits";
    }
    byId("bound-answer").textContent = answer;
}
function selectBound(word) {
    if (Array.from(boundWord.options).some(o => o.value === word)) boundWord.value = word;
    updateBound();
}
boundWord.addEventListener("change", updateBound);
boundPeriod.addEventListener("input", updateBound);
for (const a of document.querySelectorAll("a[data-bound]"))
    a.addEventListener("click", () => selectBound(a.dataset.bound));
selectBound(new URLSearchParams(location.search).get("bound") || "LRR");
byId("calculator").hidden = false;
