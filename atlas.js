"use strict";
const rows = atlasRows.map(values => Object.fromEntries(atlasFields.map((key,i) => [key,values[i]])));
const byWord = new Map(rows.map(row => [row.rule,row]));
const el = id => document.getElementById(id);
const fmt = n => n.toLocaleString("en-US");
const sign = n => n > 0 ? "+"+n : n < 0 ? "−"+Math.abs(n) : "0";
const sourceRepo = "https://github.com/lcww1/turmite-highway-atlas/blob/main/";
const featured = "LLRLLLLRLLRLLRRR";
const perPage = 24;
let page = 0;
const updatePager = pageJump(index => {
    page = index;
    renderList();
    el("count").focus({preventScroll: true});
    el("count").scrollIntoView({behavior: "instant", block: "start"});
});
let selected = "";
function link(url,label) {
    const a=document.createElement("a");
    a.href=url;
    a.textContent=label;
    return a;
}
function showRule(word) {
    const row=byWord.get(word);
    if (!row) return;
    el("specimen").hidden=false;
    el("evidence-link").href="coverage.html#"+word;
    selected=word;
    document.title=word+" · Turmite Highway Atlas";
    el("rule-name").textContent=word;
    el("collection").textContent=word.length+"-letter rule";
    const image=row.image;
    el("plate").src=image;
    el("plate").alt=word+" highway: twelve translated periods and a close view of one period";
    el("full-plate").href=image;
    el("permalink").href=sourceRepo+"rules/"+String(word.length).padStart(2,"0")+"/"+word+".md";
    const drift="("+sign(row.dx)+", "+sign(row.dy)+")";
    const measurements=[["Path onset",fmt(row.path_onset)],["Pose onset",fmt(row.pose_onset)],
        ["Full-event onset",fmt(row.full_onset)],["Least period",fmt(row.least_period)],["Drift (east, north)",drift]];
    el("metrics").replaceChildren(...measurements.map(([label,value])=>{
        const item=document.createElement("div"), key=document.createElement("small"), number=document.createElement("strong");
        key.textContent=label;number.textContent=value;item.append(key,number);return item;
    }));
    el("prior-title").textContent=row.prior_status;
    el("prior-note").textContent=row.source_note;
    el("prior-links").replaceChildren(link(row.source,row.source_label));
    if (row.second_source) el("prior-links").append(" · ",link(row.second_source,row.second_label));
    el("shape-title").textContent=row.shape_status;
    el("order-title").textContent=row.traversal_status;
    el("shape").textContent=row.geometry_note;
    if (row.geometry_source) {
        let label = row.proof === "Blank-start forward-ray certificate" ? "Published turn cycle" : "Earlier rule record";
        if (row.traversal_status === "First archived here in reviewed sources") label = "Earlier illustrated footprint";
        if (["LLRLRLR", "LLRLRLRLLRLRLR", "LLLLLLLLLLRLRLLR"].includes(word)) label = "Earlier volunteer record";
        if (row.traversal_status === "Apparently new traversal" || word === "LLLLLLLLRL") label = "Earlier drawing";
        if (word === "LLLLLLLRL") label = "Published turn cycle";
        if (word === "LLLLLLLLLLLRL") label = "Earlier volunteer record";
        if (word === "LLLLRLRRL") label = "Earlier 484-move example";
        if (row.geometry_source.endsWith(".csv.gz")) label = "Archived comparison turns";
        el("shape").append(" ", link(row.geometry_source, label));
    }
    el("shape-page").href="shapes/"+atlasShapePages[row.trace_rule]+".html";
    const compact = row.least_period>100000;
    const sheet = word.length===15 ? "fifteen" : "sixteen";
    el("trace").textContent=compact ? "Compact trace and pose (ZIP)" : "Download period CSV";
    el("trace").href=compact ? "data/"+sheet+"/evidence.zip" : "data/traces/"+row.trace_rule+".csv";
    el("proof-note").textContent=row.proof.includes("Prefix theorem")
        ? "The opening "+row.trace_rule+" fixes the head path and every read for any finite suffix. The matching rules share this plate."
        : row.proof+". The recorded period starts at the first repeating full event. Each trace row gives the physical position, incoming heading and symbol read.";
    if (row.proof.startsWith("Radeon ten ·")) {
        el("proof-note").append(" Two numerical walks check the blank entrance. Lean proves propagation given that entrance. ",
            link("data/radeon-ten/records.csv","Compare the 21 results."));
    } else if (row.proof.startsWith("Radeon twelve ·")) {
        el("proof-note").append(" Two numerical walks check the blank entrance. Lean proves propagation given that entrance. ",
            link("data/radeon-twelve/records.csv","Compare the twenty results."));
    } else if (row.prior_status==="Priority unassessed") {
        el("proof-note").append(" Two numerical walks check the blank entrance and all three clocks. ",
            link("data/frontier/lean/Cases/"+word+".lean","Lean proves continuation given that entrance."),
            " ",link("frontier.html#"+word,"View the frontier record."));
    }
    if (row.proof.startsWith("Late twelve ·")) {
        el("proof-note").append(" Two walks from blank establish the entrance numerically. Lean proves propagation given that entrance. ",
            link("data/late-twelve/records.csv", "Compare all seven records."));
    }
    if (compact) {
        el("proof-note").textContent=row.proof+". The last period of reads.bin and the full-onset pose in meta.txt reconstruct each departure. ";
        el("proof-note").append(link("data/"+sheet+"/"+word+"-detail.png", "Full-resolution period map"),
            " · ", link(sheet+".html#"+word, "Inspect crossing counts"));
    }
    if (["LLLRL","LLLRLLLLRL","LLLRLLLLRLLLLRL"].includes(word)) {
        el("proof-note").append(" ",link("family24.html","Compare the four length-five orders and inspect the blank entrance."));
    }
    if (word === "LLRLRRLR") {
        el("proof-note").append(" ", link("sweep.html#family", "Compare finite starting colours with least periods 272 + 64k."));
    }
    if (["LLLLRRLR","LLLLRRLRLLLLRRLR","LLLLRLRR","LLLLRLRRLLLLRLRR"].includes(word)) {
        el("proof-note").append(" ", link(el("shape-page").getAttribute("href") + "#departures", "Follow repeated visits to one cell."));
    }
    if (["LLRRLRLRL","LLRRLRLRLRRLL","LLLLLLLRRRL"].includes(word)) {
        el("proof-note").append(" ", link(el("shape-page").getAttribute("href") + "#crossings", "Compare 268, 288 and 620 moves across the same strip."));
    }
    if (word === "LRLRLRRLR") {
        el("proof-note").append(" ", link(el("shape-page").getAttribute("href") + "#half-step", "Inspect the eleven unmatched edges."));
    }
    if (["LLLLLRLRRL", "LLLLRLRRL", "LLLRRRLLL"].includes(word)) {
        el("proof-note").append(" ", link(el("shape-page").getAttribute("href") + "#equal-distance", "Compare 484, 488 and 1,772 moves over the same distance."));
    }
    if (word === "LLLLRLRRL" || word === "LLLRRRLLL") {
        el("proof-note").append(" ", link(el("shape-page").getAttribute("href") + "#comparison", "See where two 484-move walks diverge."));
    }
    if (word === "LRRRLRRL" || word === "LRRRLRRLLRRRLRRL") {
        el("proof-note").append(" ", link(el("shape-page").getAttribute("href") + "#comparison", "Compare two 564-move walks three steps at a time."));
    }
    if (/^L{5,14}RL$/.test(word) || word === "LLLLLLRLLLLLLLRL") {
        el("proof-note").append(" ", link(el("shape-page").getAttribute("href") + "#single-right", "Compare the twenty-two lengths and their square loops."));
    }
    if (["LLRLRLR", "LLRLRLRLLRLRLR", "LLLLLLLLLLRLRLLR"].includes(word)) {
        el("proof-note").append(" ", link(el("shape-page").getAttribute("href") + "#comparison", "Compare ten traversals of the same 40 edges."));
    }
    if (["LLLLLRL", "LLLLLRLLLLLLRL"].includes(word)) {
        el("proof-note").append(" ", link(el("shape-page").getAttribute("href") + "#period-340", "Why do the two colour cycles start 16 moves apart?"));
    }
    if (word === "LLRLRL") {
        el("proof-note").append(" ", link("llrlrl.html", "Compare the blank start with Figure 14 and check the ten-billion-move replay."));
    }
    if (["LLRRLLRRRLRL", "LLRLRRLRLLRL"].includes(word)) {
        el("proof-note").append(" ", link("https://github.com/lcww1/turmite-highway-atlas/pull/1", "Tim McNamara (timClicks) contributed this card, its onset measurements, illustration and trace."));
    }
    el("proof-note").append(" ", link(sourceRepo + "rules/" + String(word.length).padStart(2, "0") +
        "/" + word + ".md#check-the-evidence", "Check the evidence for " + word));
}
const sweepRules = new Set(["LRRLRLLR", "LRLRL", "LRRLR", "LRRLRRRL", "LLRRRLRR", "LLLLRLLLLLR", "LLLRLLLLRLL", "LLRLRRLRLRR"]);
function renderList() {
    const query=el("search").value.trim().toUpperCase(), status=el("priority").value;
    const shape=el("shape-filter").value, traversal=el("traversal-filter").value;
    const later = el("later-record");
    const isWord = /^L[LR]{0,15}$/.test(query);
    later.hidden = !isWord || byWord.has(query);
    if (!later.hidden) {
        const extra = sweepRules.has(query);
        later.replaceChildren(link((extra ? "sweep.html#" : "coverage.html#") + query,
            query + (extra ? " · view the later highway proof and trace" : " · check evidence in rule coverage")));
    }
    const campaign=el("campaign").value;
    const filtered=rows.filter(r=>(!campaign || (campaign==="hundred-billion" ? hundredBillionRules.has(r.rule) : campaign==="ten-billion" ? tenBillionRules.has(r.rule) : campaign==="radeon-ten" ? r.proof.startsWith("Radeon ten ·") : campaign==="radeon-twelve" ? r.proof.startsWith("Radeon twelve ·") : r.rule.length===16 && r.prior_status==="Priority unassessed")) &&
        (!status || r.prior_status===status) &&
        (!shape || r.shape_status===shape) && (!traversal || r.traversal_status===traversal) &&
        r.rule.includes(query));
    const order=el("order").value;
    filtered.sort((a,b)=>{
        if (query && (a.rule===query)!==(b.rule===query)) return a.rule===query ? -1 : 1;
        const diff=order==="late" ? b.path_onset-a.path_onset : order==="early" ? a.path_onset-b.path_onset :
            order==="period" ? b.least_period-a.least_period : 0;
        return diff || a.rule.length-b.rule.length || a.rule.localeCompare(b.rule);
    });
    const pages=Math.ceil(filtered.length/perPage);
    page=updatePager(page,pages);
    const visible=filtered.slice(page*perPage,(page+1)*perPage);
    el("count").textContent=!filtered.length && !later.hidden ? "No exact plate in this catalogue." : filtered.length ? fmt(filtered.length)+(filtered.length===1?" matching rule":" matching rules") : "No matching rules. Try a shorter word or another assessment.";
    el("list").replaceChildren(...visible.map(r=>{
        const tr=document.createElement("tr");
        if(r.rule===selected) tr.className="selected";
        const first=tr.insertCell();
        const a=link("#"+r.rule,r.rule);
        a.addEventListener("click",()=>{if(location.hash==="#"+r.rule)el("specimen").scrollIntoView();});
        first.append(a);
        for (const value of [fmt(r.path_onset),fmt(r.least_period),"("+sign(r.dx)+", "+sign(r.dy)+")",r.prior_status,r.shape_status,r.traversal_status])
            tr.insertCell().textContent=value;
        return tr;
    }));
}
function route(scroll) {
    const word=location.hash.slice(1).toUpperCase();
    if(!byWord.has(word) && sweepRules.has(word)){location.replace("sweep.html#"+word);return;}
    const detail = byWord.has(word) || word==="SPECIMEN";
    if (detail) {
        showRule(byWord.has(word) ? word : selected || featured);
    } else {
        document.title = "Turmite Highway Atlas";
        el("specimen").hidden = true;
    }
    renderList();
    if (detail) {
        el("specimen").focus({preventScroll:true});
        el("specimen").scrollIntoView({behavior:scroll ? "auto" : "instant"});
    } else if (word==="CATALOGUE") {
        el("catalogue").scrollIntoView({behavior:"instant"});
    }
}
el("catalogue-search").addEventListener("submit", event => {
    event.preventDefault();
    const word = el("search").value.trim().toUpperCase();
    if (!/^L[LR]{0,15}$/.test(word)) {
        el("search-feedback").textContent="Enter 1 to 16 letters, L or R, beginning with L. For a mirror word, swap every L and R.";
    } else if (byWord.has(word) || sweepRules.has(word)) {
        if (location.hash === "#"+word) route(true);
        else location.hash = word;
    } else location.assign("coverage.html#"+word);
});
el("catalogue-search").addEventListener("reset", event => {
    event.preventDefault();
    for (const id of ["search","campaign","priority","shape-filter","traversal-filter"]) el(id).value="";
    el("order").value="late";
    el("search-feedback").textContent="";
    page=0;
    renderList();
    el("search").focus();
});
el("search").addEventListener("input", () => {el("search-feedback").textContent="";});
for(const id of ["search","order","campaign","priority","shape-filter","traversal-filter"])
    el(id).addEventListener(id==="search"?"input":"change",()=>{page=0;renderList();});
window.addEventListener("hashchange",()=>route(true));
const initialView=new URLSearchParams(location.search).get("view");
if (["frontier","hundred-billion","ten-billion","radeon-twelve","radeon-ten"].includes(initialView)) {
    el("assessments").open=true;
    el("campaign").value=initialView;
}
if (["determinations","traversals","footprints"].includes(initialView)) {
    el("assessments").open=true;
    el("priority").value="Apparently novel";
    if (initialView==="traversals") el("traversal-filter").value="Apparently new traversal";
    if (initialView==="footprints") el("shape-filter").value="Apparently new footprint";
}
route(false);
