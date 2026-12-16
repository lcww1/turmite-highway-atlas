"""Verify the length-five entrance, seed orders and the 24-edge reduction."""
import argparse
import csv
from hashlib import sha256
import io
from itertools import product
import json
from pathlib import Path
import shutil
import tempfile
import zipfile

from build_shape_index import digest, draw_id
from shape_geometry import DELTAS, edge_pattern, primitive, shape_word
from verify_exceptions import exceptional
from verify_extensions import ROOT, compile_walkers, record, replay, table, window
from verify_shapes import common_strip_match, read_rows

DATA = ROOT/"data"
FOLDER = DATA/"family-24"
RULE = "LLLRL"
SID = "a4f247deee76e60d0f997f63f8905374304ac8f6b383148226f248231e0aa473"
CLOCK = 8817704198
INFO = dict(rule=RULE,period=332,dx=2,dy=-2,path=8817703943,pose=8817703944,
            full=8817704078,certified_from=8817704939)


def load(name):
    return json.loads((FOLDER/(name+".json")).read_text())


def export(name,rows,write):
    s = io.StringIO()
    writer = csv.DictWriter(s,fieldnames=list(rows[0]),lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    dest = FOLDER/(name+".csv")
    if write:
        dest.write_text(s.getvalue())
    assert dest.read_text()==s.getvalue()
def seed(c):
    """Local east-facing seed from Second.paint, using the b=1 representative."""
    assert 0<=c<=3
    board = {}
    for val,points in [
        (3,[(0,0),(0,-1),(-1,-1),(-2,0),(-3,0),(-2,-3),(1,-2),(2,-1),(1,-1),(0,1),(-1,1),(-3,-3)]),
        (2,[(-1,0),(-4,1),(-5,1)]),
        (1,[(-4,0),(-3,-1),(-5,0),(-1,-3),(-1,-2),(0,-2),(-3,-2),(-4,-2),(-1,-4),(-2,-4),(-1,-5)]),
        (4,[(-4,-1),(-2,-2),(-2,-1),(-3,-4),(0,-3),(1,-3),(-4,-3),(-2,-5)]),
        ((2-c)%5,[(2,-2),(2,-3)]), (3-c,[(3,-2),(3,-3)])]:
        for p in points:
            assert p not in board
            if val:
                board[p] = val
    return state(0,0,0,1,board)


def state(t,x,y,h,board):
    return dict(format="turmite-golly-state-v1",rule="LLLRL",step=t,head=[x,y,h,1],
                cells=sorted([[u,v,c] for (u,v),c in board.items() if c],key=lambda a:(a[1],a[0])))


def fingerprint(record):
    return sha256((json.dumps(record,sort_keys=True,separators=(",",":"))+"\n").encode()).hexdigest()


def check_endpoints(initial, checkpoints, cycle):
    x,y,h,_ = initial["head"]
    board = {(u,v):v0 for u,v,v0 in initial["cells"]}
    start = initial["step"]
    checks = {a["step"]-start:a for a in checkpoints}
    assert sorted(checks)==[len(cycle[0]),332,664]
    turns = "".join(cycle)*2
    for i,t in enumerate(turns,1):
        val = board.get((x,y),0)
        assert RULE[val]==t
        board[x,y] = (val+1)%5
        h = (h+(1 if t=="R" else -1))%4
        dx,dy = DELTAS[h]
        x,y = x+dx,y+dy
        if i in checks:
            snapshot = state(start+i,x,y,h,board)
            ref = checks[i]
            assert snapshot["head"]==ref["head"] and len(snapshot["cells"])==ref["nonzero"]
            assert fingerprint(snapshot)==ref["sha256"]


def split_cycle(c):
    return exceptional(5,(0,1,c)),exceptional(5,(0,0,3-c))


def projection(data,x,y):
    # In the observed frame local (u,v) is physical (x+v,y-u).
    points = {}
    for k,low in zip(range(-6,7),(3,2,-1,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5)):
        for u in range(low,min(2113-x-k,y+2127)+1):
            a,b = x+u+k,y-u
            assert a>=-1968 and b<=1656
            val = data[(b+2127)*4082+a+1968]
            if val:
                points[a,b] = val
    return points


def check_entry(blank):
    trace,turns = record(INFO,DATA/"traces/LLLRL.csv")
    assert window(INFO,FOLDER,trace)==(INFO["path"]-1,INFO["full"]+4*332)
    assert (FOLDER/"frame.txt").read_text()=="step 8817704198 head 1083 -1441 2 bounds -1968 -2127 2113 1656\n"
    with zipfile.ZipFile(FOLDER/"snapshot.zip") as z:
        raw = z.read("tape.bin")
    assert len(raw)==4082*3784 and max(raw)<5
    assert sha256(raw).hexdigest()=="7ccf901bf41fd353af56f667e567a00fd783214e2c78288f7f9c0b60f5c96f99"
    if blank:
        with tempfile.TemporaryDirectory() as tmp:
            tmp = Path(tmp)
            compile_walkers(tmp)
            folder = tmp/"five"
            folder.mkdir()
            for name in ("window.csv","frame.txt"):
                shutil.copyfile(FOLDER/name,folder/name)
            shutil.copyfile(DATA/"traces/LLLRL.csv",folder/"trace.csv")
            replay(INFO,folder,tmp,raw)
    data = bytearray(raw)
    board = {(1083+v,-1441-u):c for u,v,c in seed(0)["cells"]}
    assert load("entrance")==state(CLOCK,1083,-1441,2,board)
    events = table(FOLDER/"window.csv")[CLOCK-INFO["path"]+1:]
    for i,(t,x,y,h,c) in enumerate(events):
        addr = (y+2127)*4082+x+1968
        assert t==CLOCK+i and data[addr]==c
        if i in (0,158,332):
            k = (0,158,332).index(i)
            assert (x,y,h)==(1083+k,-1441-k,2)
            ahead = projection(data,x,y)
            assert len(ahead)==(38,35,38)[k]
            assert all(board.get(p,0)==v for p,v in ahead.items())
            assert projection_from_sparse(board,x,y)==ahead
        assert board.get((x,y),0)==c
        board[x,y]=data[addr]=(c+1)%5
    start = CLOCK-INFO["full"]
    assert start==120 and turns[start:]+turns[:start]=="".join(split_cycle(0))
    return turns


def projection_from_sparse(board,x,y):
    lower = (3,2,-1,-2,-2,-3,-3,-4,-4,-4,-4,-5,-5)
    out = {}
    for (a,b),v in board.items():
        u,k = y-b,a-x-(y-b)
        if -6<=k<=6 and u>=lower[k+6] and v:
            out[a,b] = v
    return out


def reductions(reference):
    # A run with 4q+r left turns has the same edge set and exit pose
    # after replacing q by min(q,1). The six variable counts therefore
    # contribute only their zero/nonzero pattern.
    masks = {}
    for n in range(5,8):
        for abc in product(range(n-4),range(n-3),range(n-1)):
            other = tuple(n-k-a for k,a in zip((5,4,2),abc))
            pattern = "".join("1" if a else "0" for a in abc+other)
            cycle = exceptional(n,abc)+exceptional(n,other)
            lengths = [len(g) for g in cycle[1:].split("R")]
            assert len(lengths)==58
            assert [i for i in range(58) if (lengths*2)[i:i+4]==[0,0,1,2]]==[0,29]
            small = "".join("R"+"L"*(g%4+4*bool(g>=4)) for g in lengths)
            assert masks.setdefault(pattern,small)==small
    # Both a and A may vanish only at n=5. Neither of the other
    # two pairs can vanish together. At n=5 exactly one of b,B is positive.
    expected = {a+b+c+A+B+C for a,A in ("00","01","10","11")
                for b,B in ("01","10","11") for c,C in ("01","10","11")
                if a+A!="00" or b+B!="11"}
    assert set(masks)==expected and len(expected)==33
    result = []
    for mask,t in sorted(masks.items()):
        e = edge_pattern(t)
        assert e[:2]==(1,1) and len(e[2])==24 and draw_id(e)==SID
        assert common_strip_match(reference,t)
        result.append(dict(abcABC=mask,shortened_walk=t,shape_id=SID))
    return result


def census():
    found = []
    for name in ("shape-members","nine","ten","eleven","sweep","thirteen","fourteen","fifteen","sixteen"):
        atlas = name=="shape-members"
        path = DATA/"shape-members.csv" if atlas else DATA/name/"certificates.csv"
        for i,r in enumerate(read_rows(path),2):
            if r["shape_id"]!=SID:
                continue
            w = r["rule"]
            if atlas or name in ("nine","ten","eleven","sweep"):
                if atlas:
                    f = DATA/"traces"/(r["trace_rule"]+".csv")
                else:
                    f = DATA/name/(w+".csv") if name=="sweep" else DATA/name/w/"trace.csv"
                fields = read_rows(f)
            else:
                with zipfile.ZipFile(DATA/name/"evidence.zip") as z:
                    fields = list(csv.DictReader(z.read(w+"/trace.csv").decode().splitlines()))
            t = "".join(w[int(q["read"])] for q in fields)
            assert len(t)==int(r["least_period"] if atlas else r["period"])
            assert draw_id(edge_pattern(t))==SID and digest(shape_word(t))==r["traversal_id"]
            found.append(dict(rule=w,source=name,line=i,period=len(t),rights=t.count("R"),
                              traversal_id=r["traversal_id"]))
    assert len(found)==len({r["rule"] for r in found})==132
    assert len({r["traversal_id"] for r in found})==121
    assert {r["rule"]:r["rights"] for r in found if r["period"]==332}=={
        RULE:58,RULE*2:58,RULE*3:58,"LLLRRLRLLLLLLRLL":86}
    return found


def check_chain_files(proposals=None):
    """Check manifest continuity and the published source assembly. Run Lean for the proof."""
    folder = FOLDER/"blank"
    rows = read_rows(folder/"segments.csv")
    assert len(rows)==1680
    rights = blocks = 0
    for i,row in enumerate(rows):
        assert int(row["part"])==i and int(row["first_completed_rights"])==rights
        end = int(row["next_completed_rights"])
        assert end==min(rights+1048576,1761316214) and end>rights
        count = int(row["kernel_blocks"])
        assert count==(end-rights+32767)//32768
        h = row["start_file_sha256"]
        if i:
            assert len(h)==64 and bytes.fromhex(h).hex()==h
            if proposals:
                assert sha256((proposals/f"{i}.txt").read_bytes()).hexdigest()==h, i
        else:
            assert h=="blank"
        blocks += count
        rights = end
    assert (rights,blocks)==(1761316214,53752)
    imports = "\n".join(f"import Parts.Five{i:04d}" for i in range(len(rows)))
    template = (folder/"BlankFive.lean").read_text()
    assert template.count("-- INSERT IMPORTS")==1
    assert template.replace("-- INSERT IMPORTS",imports)==(folder/"BlankProof.lean").read_text()


def verify(blank=False,write=False):
    reference = check_entry(blank)
    assert draw_id(edge_pattern(reference))==SID
    export("masks",reductions(reference),write)
    walks = census()
    export("walks",walks,write)
    checkpoints = load("endpoints")
    check_endpoints(load("entrance"),checkpoints["entrance"],split_cycle(0))
    splits = []
    for c in range(4):
        first,second = split_cycle(c)
        t = first+second
        assert len(t)==332 and len(first)==158+8*c and primitive(t)==t
        assert t.count("R")==58 and common_strip_match(reference,t)
        assert draw_id(edge_pattern(t))==SID
        assert load(f"seed{c}")==seed(c)
        check_endpoints(seed(c),checkpoints[f"seed{c}"],(first,second))
        tid = digest(shape_word(t))
        assert (tid==digest(shape_word(reference)))==(c==0)
        splits.append(dict(c=c,first=len(first),second=len(second),traversal_id=tid,turns=t))
    assert len(set(r["traversal_id"] for r in splits))==4
    export("splits",splits,write)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--blank",action="store_true",help="Recompute the physical snapshot and exact clocks")
    parser.add_argument("--write",action="store_true",help="Regenerate the three derived CSVs")
    parser.add_argument("--proposals",type=Path,help="Compare the 1,679 proposal files with the Lean manifest")
    args = parser.parse_args()
    check_chain_files(args.proposals)
    verify(args.blank,args.write)
    print("33 masks, four length-five orders, 15 endpoints, 132 records and 121 orders verified.")
