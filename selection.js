(() => {
    const get = id => document.getElementById(id);
    const table = JSON.parse(get("selectionData").textContent);
    const pick = get("word24");
    const fmt = v => Number(v).toLocaleString("en-GB");
    const buttons = [...get("orders24").querySelectorAll("button")];
    function select(row) {
        const c = row.c, rule = row.rule;
        const base = "data/family-24/selection/" + rule + "/";
        for (const b of buttons) b.setAttribute("aria-pressed", String(b.dataset.c === c));
        pick.replaceChildren(...table.filter(r => r.c === c).map(r =>
            new Option(r.n + " letters · " + fmt(r.path) + " moves",r.rule)));
        pick.value = rule;
        get("chosen24").textContent = rule;
        get("clocks24").textContent = "Path " + fmt(row.path) + " · Pose " + fmt(row.pose)
            + " · Full event " + fmt(row.full) + " · Drift (" + row.dx + ", " + row.dy + ")";
        get("proof24").src = get("plateLink24").href = base + "plate.png";
        get("proof24").alt = rule + " from blank, period 332, displacement (" + row.dx + ", " + row.dy + ")";
        get("cycle24").href = "family24.html#order" + c;
        get("trace24").href = base + "trace.csv";
        get("window24").href = base + "window.csv";
    }
    function show(row) {
        select(row);
        try { history.replaceState(null,"","#"+row.rule); } catch (e) { /* Local files can restrict history. */ }
    }
    for (const b of buttons) b.onclick = () => show(table.find(r => r.c === b.dataset.c));
    pick.onchange = () => show(table.find(r => r.rule === pick.value));
    for (const a of document.querySelectorAll("[data-case], [data-example]")) {
        a.onclick = e => {
            if (e.ctrlKey || e.shiftKey || e.metaKey || e.altKey) return;
            e.preventDefault();
            show(table[Number(a.dataset.case ?? a.dataset.example)]);
            pick.focus({preventScroll:true});
            get("selection").scrollIntoView();
        };
    }
    function locate() {
        const hash = location.hash.slice(1);
        const row = table.find(r => r.rule === hash || "order"+r.c === hash);
        if (row) select(row);
        return !!row;
    }
    get("selection").hidden = false;
    if (!locate()) select(table[0]);
    window.addEventListener("hashchange",locate);
})();
