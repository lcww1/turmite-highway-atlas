"use strict";
const shapeSearch = document.getElementById("shape-search");
const shapeCards = [...document.querySelectorAll(".drawing-grid article")];
const shapeCount = document.getElementById("shape-count");
const shapeSet = document.getElementById("shape-set");
const initialSet = new URLSearchParams(location.search).get("set");
if (["13","shared"].includes(initialSet)) shapeSet.value=initialSet;
function filterDrawings() {
    const query = shapeSearch.value.trim().toUpperCase().replaceAll(",", "");
    let visible = 0;
    for (const card of shapeCards) {
        const terms = /^\d+$/.test(query) ? card.dataset.periods : card.dataset.words;
        const inSet = shapeSet.value==="all" || (shapeSet.value==="13" ?
            card.dataset.set!=="existing" : card.dataset.set==="shared");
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
