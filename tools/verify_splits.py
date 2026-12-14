"""Find all single-right block boundaries in the 22 archived blank periods."""
import argparse
import csv
import io
import tempfile
import zipfile
from hashlib import sha256
from pathlib import Path
from verify_extensions import check_entrance, compile_walkers, record, replay, window
import json

from verify_extensions import ROOT, DATA, block, table


def rows():
    info = json.loads((DATA/"certificates.json").read_text())
    records = []
    for n in range(7,29):
        word = "L"*(n-2)+"RL"
        f = ROOT/"data/traces"/(word+".csv") if n<=16 else DATA/str(n)/"trace.csv"
        turns = "".join(word[row[-1]] for row in table(f))
        assert turns.count("R")==42 and len(turns)==56*n-52
        starts = []
        for phase,ch in enumerate(turns):
            if ch!="R":
                continue
            cycle = turns[phase:]+turns[:phase]
            runs = [len(r) for r in cycle[1:].split("R")]
            if any(runs[j]%4 for j in (5,18,20)):
                continue
            triple = tuple(runs[j]//4 for j in (5,18,20))
            other = tuple(n-2-2*j-v for j,v in enumerate(triple))
            if min(other)<0:
                continue
            first,second = block(n,triple),block(n,other)
            if cycle!=first+second:
                continue
            starts.append((phase,triple,other,len(first)))
        assert len(starts)==2
        for i,(phase,abc,other,length) in enumerate(starts):
            opposite = starts[1-i]
            assert opposite[0]==(phase+length)%len(turns) and opposite[1]==other
            assert length==16*n+22+8*sum(abc)
            records.append(dict(rule=word,n=n,phase=phase,a=abc[0],b=abc[1],c=abc[2],
                                moves=length,other_phase=opposite[0],other_moves=opposite[3],
                                target_c=n-7,match=int(abc==(0,0,n-7))))
        if n>=17:
            proof = info["blank"][n-17]
            start, = [r for r in starts if r[0]==proof["phase"]]
            assert [list(start[1]),list(start[2])]==proof["splits"]
    assert len(records)==44
    assert [r["n"] for r in records if r["a"]==r["b"]==0]==[8,10,21,22,25,26]
    assert [r["n"] for r in records if r["match"]]==[25,26]
    return records


def check_table(records, fresh):
    """Classify recorded splits and tie every available trace to its cited pose."""
    source = DATA/"entrances.csv"
    assert sha256(source.read_bytes()).hexdigest()=="53af58efc75b3bdcbeccdc1ecd2f1c3a5f246989b2f9c331752ad3847a835bc8"
    with source.open() as f:
        survey = [{k:int(v) for k,v in r.items()} for r in csv.DictReader(f)]
    assert [r["n"] for r in survey]==list(range(7,690))
    matches,exceptions,zero = [],[],[]
    for r in survey:
        n = r["n"]
        if r["rights_per_block"]==29:
            assert r["period"]==80*n-68
            exceptions.append(n)
            continue
        assert r["rights_per_block"]==21 and r["period"]==56*n-52
        assert [r[j]+r[k] for j,k in zip("abc","ABC")]==[n-2,n-4,n-6]
        for keys in ("abc","ABC"):
            a,b,c = (r[k] for k in keys)
            assert min(a,b,c)>=0
            if a==b==0:
                zero.append(n)
                if c==n-7:
                    matches.append(n)
    assert exceptions==[65,143,283] and len(set(zero))==80 and matches==[25,26,236]
    info = json.loads((DATA/"certificates.json").read_text())["blank"]
    with (ROOT/"data/highways.csv").open() as f:
        atlas = {r["rule"]:r for r in csv.DictReader(f)}
    for r in survey[:22]+[survey[236-7]]:
        n = r["n"]
        word = "L"*(n-2)+"RL"
        if n<=16:
            a = atlas[word]
            start = int(a["full_onset"])
            dx,dy = int(a["dx"]),int(a["dy"])
            file = ROOT/"data/traces"/(word+".csv")
        else:
            a = info[n-17] if n<=28 else json.loads((DATA/"236/certificate.json").read_text())
            assert a["rule"]==word
            start,dx,dy = a["full"],a["dx"],a["dy"]
            file = DATA/str(n)/"trace.csv"
        trace = table(file)
        assert (len(trace),dx,dy)==(r["period"],r["dx"],r["dy"])
        periods,i = divmod(r["step"]-start,len(trace))
        assert periods>=0
        _,x,y,h,_ = trace[i]
        assert (x+periods*dx,y+periods*dy,h)==(r["x"],r["y"],r["heading"])
        t = "".join(word[u[-1]] for u in trace)
        pair = [tuple(r[k] for k in keys) for keys in ("abc","ABC")]
        assert t[i:]+t[:i]==block(n,pair[0])+block(n,pair[1])
        if n<=28:
            row, = [z for z in records if z["n"]==n and z["phase"]==i]
            assert tuple(row[k] for k in "abc")==pair[0]
    verify_236(a,fresh)


def verify_236(a,fresh):
    d = DATA/"236"
    assert [a[k] for k in ("period","dx","dy","path","pose","full","entry","certified_from")]==[
        13164,-2,-2,8718569572,8718569573,8718578021,8718578023,8718814975]
    for name in ("trace","window"):
        assert sha256((d/(name+".csv")).read_bytes()).hexdigest()==a[name+"_sha256"]
    trace,t = record(a,d/"trace.csv")
    window(a,d,trace)
    assert a["phase"]==2 and a["splits"]==[[0,0,229],[234,232,1]]
    parts = [block(236,r) for r in a["splits"]]
    assert t[2:]+t[:2]=="".join(parts)
    assert list(map(len,parts))==a["blocks"]==[5630,7534]
    with zipfile.ZipFile(d/"snapshot.zip") as archive:
        raw = archive.read("tape.bin")
    assert sha256(raw).hexdigest()==a["snapshot_sha256"]
    frame = (d/"frame.txt").read_text().split()
    assert int(frame[1])==a["full"] and tuple(map(int,frame[3:6]))==trace[0][:3]
    left,bottom,right,top = map(int,frame[7:])
    width,height = right-left+1,top-bottom+1
    board = bytearray(raw)
    assert len(board)==width*height and max(board)<236
    def index(x,y):
        assert left<=x<=right and bottom<=y<=top
        return (y-bottom)*width+x-left
    for x,y,h,c in trace[:2]:
        assert board[index(x,y)]==c
        board[index(x,y)]=(c+1)%236
    x,y,h,_ = trace[2]
    assert [x,y,h]==a["head"]==[-352,-425,1]
    assert len(board)-board.count(0)==a["nonzero_at_entry"]==725364
    check_entrance(board,index,width,height,x,y,236,a["splits"][1],(h+1)%4)
    assert "Entry matched at 8718578023. Control rejected." in (d/"check.txt").read_text()
    if fresh:
        with tempfile.TemporaryDirectory() as temp:
            tmp = Path(temp)
            compile_walkers(tmp)
            replay(a,d,tmp,raw)


def csv_text():
    data = rows()
    s = io.StringIO()
    writer = csv.DictWriter(s,fieldnames=list(data[0]),lineterminator="\n")
    writer.writeheader()
    writer.writerows(data)
    return s.getvalue()


def split_panel():
    lines = []
    for r in rows():
        if r["a"] or r["b"]:
            continue
        n = r["n"]
        url = "index.html#"+r["rule"] if n<=16 else "#n"+str(n)
        mark = ' class="active"' if r["match"] else ""
        label = "Yes" if r["match"] else "No"
        lines.append(f'<tr{mark}><td><a href="{url}">{n}</a></td><td>{r["c"]}</td>'
                     f'<td>{r["target_c"]}</td><td>{label}</td><td>{r["phase"]}</td></tr>')
    return f"""<section id="split-test"><h2>The split returns at length 236</h2>
<p>Among the blank walks from lengths 7 through 28, only 25 and 26 have a block with counts <strong>(0, 0, <i>n</i> − 7)</strong>. A period has two possible starting blocks. We checked both by reconstructing the entire turn cycle at every candidate phase.</p>
<p>Six of the 22 lengths have a block where both <i>a</i> and <i>b</i> vanish. The table compares the observed third count with the proposed value. Phase counts moves from full-event onset.</p>
<div class="sr-scroll" tabindex="0" role="region" aria-label="Cases with first two counts zero"><table>
<thead><tr><th>Length</th><th>Actual c</th><th>n − 7</th><th>Match</th><th>Phase</th></tr></thead>
<tbody>{''.join(lines)}</tbody></table></div>
<p>At length 27 the two triples are (2, 23, 4) and (23, 0, 17). At length 28 they are (24, 23, 0) and (2, 1, 22). The total period formula still holds in both cases.</p>
<h3 id="n236">One more match in the wider survey</h3>
<p>Of the 683 entries at lengths 7–689 in the <a href="https://github.com/lcww1/turmite-lean/blob/680978aa1eb5c1302b06b6823dc2336b4a92fb29/docs/single_right_blank_data/entrances.csv#L231">TurmiteLean entrance table</a>, 680 use this 21-right-turn block. Checking both starts gives exactly three matches, at 25, 26 and 236. The three exceptional lengths use a different block. The published split for lengths 690 and above has a nonzero first count in either order.</p>
<p>We replayed length 236 independently. The path repeats from <strong>8,718,569,572</strong> moves and the full event from <strong>8,718,578,021</strong>. The 5,630- and 7,534-move blocks give least period <strong>13,164</strong> with drift (−2, −2). The two triples are (0, 0, 229) and (234, 232, 1).</p>
<a class="shape-plate" href="data/single-right/extended/236/plate.png"><img src="data/single-right/extended/236/plate.png" width="1000" height="470" alt="Length 236 from blank, twelve periods and one enlarged period"></a>
<p><a href="data/single-right/extended/236/certificate.json">Certificate</a> · <a href="data/single-right/extended/236/trace.csv">Physical period</a> · <a href="data/single-right/extended/236/window.csv">Onset window</a> · <a href="data/single-right/extended/236/snapshot.zip">Complete tape</a> · <a href="data/single-right/extended/236/Check236.lean">Lean driver</a> · <a href="data/single-right/extended/236/check.txt">Result</a></p>
<p><a href="data/single-right/extended/entrances.csv">683 earlier entrances</a> · <a href="data/single-right/extended/splits.csv">44 starts at lengths 7–28</a> · <a href="tools/verify_splits.py">Reconstruction checker</a></p></section>"""


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write",action="store_true")
    parser.add_argument("--blank",action="store_true",help="Repeat the two independent length-236 walks")
    args = parser.parse_args()
    check_table(rows(),args.blank)
    dest = DATA/"splits.csv"
    content = csv_text()
    if args.write:
        dest.write_text(content)
    assert dest.read_text()==content
    print("44 starts and 683 survey entries checked. Matches at 25, 26 and 236. Length 236 verified.")
