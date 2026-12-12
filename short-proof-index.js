(() => {
    "use strict";
    const grid = document.getElementById("short-grid");
    const cards = [...grid.querySelectorAll("article")];
    const lengths = document.getElementById("short-length");
    const sort = document.getElementById("short-sort");
    function render() {
        const length = Number(lengths.value);
        let shown = 0;
        cards.sort((a,b) => {
            const k = sort.value, x = a.dataset, y = b.dataset;
            const order = k === "word" ? x.rule.length - y.rule.length : Number(y[k]) - Number(x[k]);
            return order || x.rule.localeCompare(y.rule);
        });
        for (const card of cards) {
            card.hidden = length !== 0 && card.dataset.rule.length !== length;
            if (!card.hidden) ++shown;
        }
        grid.replaceChildren(...cards);
        document.getElementById("short-total").textContent = shown + " of " + cards.length + " rules";
    }
    lengths.addEventListener("change",render);
    sort.addEventListener("change",render);
    render();
    document.getElementById("short-tools").hidden = false;
})();
