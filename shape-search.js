"use strict";
const shapeSearch = document.getElementById("shape-search");
const shapeCards = [...document.querySelectorAll(".drawing-grid article")];
const shapeCount = document.getElementById("shape-count");
const shapeSet = document.getElementById("shape-set");
const initialSet = new URLSearchParams(location.search).get("set");
if (["13","shared","14","shared15","15","shared16","16","sheet16","short","frontier","ten-billion","hundred-billion"].includes(initialSet)) shapeSet.value=initialSet;
function filterDrawings() {
    const query = shapeSearch.value.trim().toUpperCase().replaceAll(",", "");
    let visible = 0;
    for (const card of shapeCards) {
        const terms = /^\d+$/.test(query) ? card.dataset.periods : card.dataset.words;
        const group=card.dataset.set;
        const inSet = {all:true, "13":["added","shared"].includes(group), shared:group==="shared",
            "14":["next","next-shared"].includes(group), shared15:group==="next-shared",
            "15":["15","15-shared"].includes(group), shared16:group==="15-shared",
            frontier:["frontier","ten-billion","hundred-billion"].includes(group), "hundred-billion":group==="hundred-billion", "ten-billion":group==="ten-billion", short:group==="short", "16":group==="16", sheet16:card.dataset.sheet16==="1"}[shapeSet.value];
        const match = inSet && (!query || terms.split(" ").includes(query));
        card.hidden = !match;
        if (match) visible++;
    }
    shapeCount.textContent = visible === 1 ? "1 drawing" : visible + " drawings";
}
shapeSearch.closest(".shape-search").hidden = false;
shapeSearch.addEventListener("input", filterDrawings);
shapeSet.addEventListener("change", filterDrawings);
filterDrawings();
