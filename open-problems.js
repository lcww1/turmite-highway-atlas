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
