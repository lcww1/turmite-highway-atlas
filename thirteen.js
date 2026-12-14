(() => {
  "use strict";
  const get = id => document.getElementById(id);
  const data = JSON.parse(get("paths13").textContent);
  const words = Object.keys(data), rows = words.map(w => get("row-" + w));
  const canvas = get("map13"), scope = get("scope13"), query = get("query13");
  const catalogue = new Set(Object.values(atlasShapePages));
  const direction = get("direction"), orientation = get("orientation");
  const initial = get("walk13").dataset.initial || (direction ? "LLRRRLLLLLRLLL" : "LLLLLRRLLRRRL");
  let selected;
  function draw() {
    const link=get("large-link"), graphic=data[selected][0].image;
    if (link) link.hidden=!graphic;
    canvas.hidden=Boolean(graphic);
    if (graphic) {
      link.href=graphic+"-detail.png";
      get("large-image").src=graphic+".png";
      get("large-image").alt="One physical period of "+selected+", north up";
      return;
    }
    const width = canvas.clientWidth, height = canvas.clientHeight;
    const ratio = window.devicePixelRatio || 1;
    canvas.width = Math.round(width * ratio);
    canvas.height = Math.round(height * ratio);
    const ctx = canvas.getContext("2d");
    ctx.scale(ratio, ratio);
    const moves = data[selected][0];
    let x=0, y=0, left=0, right=0, top=0, bottom=0;
    const points = [[0,0]];
    for (const h of moves) {
      x += [0,1,0,-1][h];
      y += [-1,0,1,0][h];
      left=Math.min(x,left); right=Math.max(x,right);
      top=Math.min(y,top); bottom=Math.max(y,bottom);
      points.push([x,y]);
    }
    const unit=Math.min((width-32)/(right-left),(height-32)/(bottom-top));
    ctx.translate((width-(left+right)*unit)/2,(height-(top+bottom)*unit)/2);
    ctx.strokeStyle="#23686a";
    ctx.lineWidth=Math.max(.8,Math.min(5,unit*.14));
    ctx.lineJoin="round";
    ctx.beginPath();
    ctx.moveTo(0,0);
    for (const [u,v] of points) ctx.lineTo(u*unit,v*unit);
    ctx.stroke();
    for (const [u,v,fill] of [[0,0,"white"],[x,y,"#e87a39"]]) {
      ctx.beginPath();
      ctx.arc(u*unit,v*unit,Math.min(7,Math.max(2,unit*.26)),0,2*Math.PI);
      ctx.fillStyle=fill;
      ctx.fill();
      ctx.lineWidth=1.6;
      ctx.stroke();
    }
  }
  function filter() {
    const q = query.value.toUpperCase().trim().replaceAll(",","");
    let n=0;
    rows.forEach((row,i) => {
      const word=words[i], [moves,,id,,batch]=data[word];
      const match = {all:true, pilot:batch!=="follow-up", follow:batch==="follow-up",
        lag:Number(row.cells[6].textContent.replaceAll(",",""))>=moves.length,
        same:id===data[selected][2]}[scope.value];
      const [bearing,spelling]=(data[word][5] || "").split("-");
      const subset=(!direction?.value || direction.value===bearing) &&
                   (!orientation?.value || orientation.value===spelling);
      row.hidden=!(match && subset && (word.includes(q) || String(moves.length)===q));
      row.classList.toggle("active", word===selected);
      if (!row.hidden) n++;
    });
    get("count13").textContent=n+" of "+words.length;
  }
  function profile() {
    const panel=get("gap-profile");
    if (!panel) return;
    const record=JSON.parse(get("gap-data").textContent)[selected];
    panel.hidden=!record;
    if (!record) return;
    const [low,values]=record, width=1000/values.length, peak=Math.max(...values);
    const slider=panel.querySelector("input");
    panel.querySelector("path").setAttribute("d",values.map((v,i)=>
      "M"+(i*width)+" 124v-"+(v*124/peak)+"h"+(width+.15)+"V124Z").join(""));
    slider.max=values.length; slider.value=values.indexOf(peak)+1;
    slider.oninput=()=>{
      const i=Number(slider.value)-1;
      panel.querySelector("rect").setAttribute("x",Math.max(0,Math.min(995,(i+.5)*width-2.5)));
      panel.querySelector("output").textContent="Gap "+(i+1)+" of "+values.length+" · "+
        values[i].toLocaleString("en-GB")+" crossings · "+(selected==="LLRLRRLRRRLLLLL"?"y − x":"y + x")+
        " from "+(low+i)+" to "+(low+i+1);
    };
    slider.oninput();
  }
  function show() {
    const hash=location.hash.slice(1);
    selected=words.includes(hash) ? hash : initial;
    const [,edges,id,,group]=data[selected];
    const cells=Array.from(get("row-"+selected).cells,cell=>cell.textContent);
    get("word13").textContent=selected;
    get("word13").href="coverage.html#"+selected;
    get("details13").textContent=cells[1]+" moves · drift "+cells[2]+" · "+edges+
      " edges per repeat · "+group+" · volunteer "+cells[7]+" · highway "+cells[8];
    const cousins=words.filter(w=>data[w][2]===id);
    const orders = new Set(cousins.map(w=>data[w][3])).size;
    get("siblings13").textContent="This drawing appears under "+cousins.length+
      (cousins.length===1 ? " rule" : " rules")+" on this sheet, with "+orders+
      (orders===1 ? " traversal." : " distinct traversals.")+" Path onset "+
      cells[3]+" · heading "+cells[4]+" · full event "+cells[5]+".";
    get("shape13").hidden=!catalogue.has(id);
    if (catalogue.has(id)) get("shape13").href="shapes/"+id+".html";
    get("walk13").hidden=get("filters13").hidden=false;
    filter();
    profile();
    draw();
    if (words.includes(hash)) get("walk13").scrollIntoView();
  }
  direction?.addEventListener("change",filter);
  orientation?.addEventListener("change",filter);
  query.addEventListener("input",filter);
  if (new URLSearchParams(location.search).get("scope")==="same") scope.value="same";
  scope.addEventListener("change",filter);
  get("table13").addEventListener("click",e=>{
    if (e.target.hash && e.target.hash===location.hash) show();
  });
  window.addEventListener("hashchange",show);
  window.addEventListener("resize",draw);
  show();
})();
