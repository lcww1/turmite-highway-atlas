"use strict";

(() => {
    const query = document.getElementById("query");
    const found = document.getElementById("found");
    const trials = document.getElementById("trials");
    const clean = text => text.toLowerCase().replaceAll(",", "").trim();
    const rows = [...trials.querySelectorAll("tbody tr")].map(row => ({
        row, fields: [...row.cells].slice(0, 4).map(cell => clean(cell.textContent))
    }));
    function filter() {
        const term = clean(query.value);
        let count = 0;
        for (const {row, fields} of rows) {
            row.hidden = !fields.some(value => value.includes(term));
            if (!row.hidden) count++;
        }
        found.value = count + " of " + rows.length;
        trials.querySelector(".sr-scroll").scrollTop = 0;
    }
    function lookup() {
        const trial = document.getElementById(location.hash.slice(1));
        if (trial && trials.contains(trial) && trial.id.startsWith("trial-")) {
            trials.open = true;
            query.value = trial.cells[0].textContent;
            filter();
            trials.scrollIntoView();
        }
    }
    query.addEventListener("input", filter);
    window.addEventListener("hashchange", lookup);
    lookup();
})();
