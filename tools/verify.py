"""Check the public catalogue, phase traces and the unbounded prefix-family argument."""
from collections import Counter
import csv
from compact_periods import LONG, compact
import itertools
import json
from pathlib import Path
import struct

ROOT = Path(__file__).resolve().parents[1]
DELTAS = [(0,1),(1,0),(0,-1),(-1,0)]

def records(path):
    with path.open() as file:
        return list(csv.DictReader(file))

def read_trace(name):
    return [tuple(int(r[k]) for k in ("x","y","incoming_heading","read"))
            for r in records(ROOT/"data/traces"/(name+".csv"))]

def check_trace(rule, trace, dx, dy):
    assert dx or dy
    x0,y0,h0,_=trace[0]
    closure=(x0+dx,y0+dy,h0,0)
    for i,(x,y,h,s) in enumerate(trace):
        assert 0<=s<len(rule) and 0<=h<4
        turn=(h+(1 if rule[s]=="R" else -1))%4
        a,b=DELTAS[turn]
        following=trace[i+1] if i+1<len(trace) else closure
        assert following[:3]==(x+a,y+b,turn), (rule,i)
    headings=tuple(row[2] for row in trace)
    assert all(headings!=headings[q:]+headings[:q]
               for q in range(1,len(trace)) if len(trace)%q==0)

def check_family(entry, expected, times):
    # Raw departure counts are independent of the suffix for as long as
    # the opening supplies every turn. The reset on future rays proves this forever.
    w=entry["rule"]
    p,t,dx,dy=map(int,(entry["period"],entry["certified_from"],entry["dx"],entry["dy"]))
    tape={}
    events=[]
    x=y=h=0
    for step in range(t+p):
        if step==t:
            before=dict(tape)
        read=tape.get((x,y),0)
        assert read<len(w), (w,step,read)
        events.append((x,y,h,read))
        h=(h+(1 if w[read]=="R" else -1))%4
        tape[x,y]=read+1
        a,b=DELTAS[h];x+=a;y+=b
    assert (x,y,h)==(events[t][0]+dx,events[t][1]+dy,events[t][2])
    # A test can differ from zero only in support(before) or support(after)-D.
    support=set(before)|{(a-dx,b-dy) for a,b in tape}
    for ax,ay in {(a,b) for a,b,_,_ in events[t:]}:
        for a,b in support:
            k=(a-ax)//dx if dx else (b-ay)//dy
            if k>=0 and (a,b)==(ax+k*dx,ay+k*dy):
                assert before.get((a,b),0)==tape.get((a+dx,b+dy),0), w
    last=[-1,-1,-1]
    for i in range(t):
        earlier=events[i]
        a,b,h,s=events[i+p]
        normalized=(a-dx,b-dy,h,s)
        for j,size in enumerate((2,3,4)):
            if earlier[:size]!=normalized[:size]:
                last[j]=i
    assert tuple(i+1 for i in last)==times,w
    assert events[times[2]:times[2]+p]==expected,w

def main():
    if not __debug__:raise RuntimeError("run without Python -O")
    rows=records(ROOT/"data/highways.csv")
    by_word={r["rule"]:r for r in rows}
    assert len(by_word)==len(rows)==5286
    sources = (ROOT/"SOURCES.md").read_text()
    readme = (ROOT/"README.md").read_text()
    categories = Counter(r["prior_status"] for r in rows)
    assert len(categories) == 6 and categories["Priority unassessed"] == 1285
    for label, n in categories.items():
        assert f"| {label} | {n:,} |" in sources, (label, n)
    assert f'**{categories["Previously reported"]:,}** rules have an earlier rule-level report' in readme
    assert f'**{categories["Repetition of a reported rule"]}** repetitions' in readme
    cache={}
    for r in rows:
        w=r["rule"];base=r["trace_rule"]
        assert w.startswith("L") and set(w)<=set("LR") and len(w)<=16
        p,dx,dy=map(int,(r["least_period"],r["dx"],r["dy"]))
        t,u,v=map(int,(r["path_onset"],r["pose_onset"],r["full_onset"]))
        assert 0<=t<=u<=v and r["source"].startswith("https://")
        assert (ROOT/r["page"]).is_file()
        if base not in cache:
            if base in LONG:
                a=LONG[base]
                assert (p,dx,dy,t,u,v)==tuple(a[k] for k in ("period","dx","dy","path","pose","full"))
                compact(base)
                trace=None  # Full dynamical and geometry checks live in verify_fifteen and verify_sixteen.
            else:
                trace=read_trace(base)
                assert len(trace)==p
                check_trace(base,trace,dx,dy)
            png=(ROOT/r["image"]).read_bytes()
            assert png[:8]==b"\x89PNG\r\n\x1a\n" and struct.unpack(">II",png[16:24])==(1000,470)
            cache[base]=trace
        reference=by_word[base]
        assert w.startswith(base)
        assert all(r[k]==reference[k] for k in ("path_onset","pose_onset","full_onset","least_period","dx","dy"))
        assert r["image"] == reference["image"]
    for base, trace in cache.items():
        image = Path(by_word[base]["image"])
        assert image.parent == Path("images") and image.suffix == ".png"
        if image.stem != base:
            other = cache[image.stem]
            assert [(x,y,h) for x,y,h,_ in trace] == [(x,y,h) for x,y,h,_ in other]
            assert all(by_word[base][k] == by_word[image.stem][k] for k in ("dx","dy"))
    archive=json.loads((ROOT/"data/proof-records.json").read_text())
    prefixes=[a for a in archive if a["kind"]=="Prefix theorem"]
    covered=set()
    for entry in prefixes:
        w=entry["rule"];r=by_word[w]
        times=tuple(int(r[k]) for k in ("path_onset","pose_onset","full_onset"))
        check_family(entry,cache[w],times)
        for n in range(17-len(w)):
            for suffix in itertools.product("LR",repeat=n):
                literal=w+"".join(suffix)
                assert by_word[literal]["trace_rule"]==w and literal not in covered
                covered.add(literal)
    assert len(prefixes)==86 and len(covered)==3158
    for record in archive:
        r=by_word[record["rule"]]
        assert [record[k] for k in ("period","dx","dy")]==[int(r[k]) for k in ("least_period","dx","dy")]
        assert int(r["full_onset"])<=record["certified_from"]
        if "no_highway_through" in record:assert int(r["path_onset"])>record["no_highway_through"]
    plates = {r["image"] for r in rows}
    print(f"{len(rows):,} rule pages, {len(plates)} distinct plates, {len(prefixes)} checked prefix theorems.")

if __name__=="__main__":main()
