"""Check the components of both switches without using the earlier walk."""
from collections import defaultdict
from pathlib import Path
from handoff import WORDS, need
from dyad import rows

HERE = Path(__file__).resolve().parent


def table(name, lengths, height):
    t = [line.split() for line in (HERE/name).read_text().splitlines()]
    need(len(t)==height and all(list(map(len,line))==lengths for line in t), name)
    return t


BEFORE = table("before.in",[67,1,40,58,53],20)
AFTER = table("after.in",[74,1,40,40,1,53],14)


def profile(t, mode):
    """M or S for incoming, Q or P for outgoing."""
    if mode=="P":
        return list(rows(t))
    result = []
    pre = mode!="Q"
    lines = BEFORE[:19 if mode=="M" else 20] if pre else AFTER
    for l,f,b,*rest in lines:
        mark,g,right = (b,f,rest[mode=="S"]) if pre else rest
        s = l
        j = 96
        start = 5 if pre else -2
        while j<t:
            s += f*(j-16-start-len(s)) + (b if j<t//2 else mark)
            j *= 2
        s += g*(t-32-start-len(s)) + right
        need(len(s)==t+{"M":21,"S":16,"Q":23}[mode], "profile width")
        result.append(s)
    return result


def boundaries(t):
    x,j = 72,96
    while x<=t-32:
        yield x
        if x==j-16:
            j *= 2
            x += 40
        else:
            x += 2


def prove(t, mode):
    medium = mode=="M"
    start = profile(t,mode)
    end = profile(t,"Q" if medium else "P")
    w = len(start[0])
    writes, used = {}, set()

    def read(x,d):
        c,e = key = x-r,d-r
        need(-1<=x<w and 2<=d<2*t, ("bounds",r,x,d))
        if key in writes:
            return writes[key]
        if c<5:
            return "A"
        need(0<=e-7<len(start) and 0<=c-5<len(start[0]),("unknown",key))
        used.add((c,e-7))
        return start[e-7][c-5]

    def step(letter):
        nonlocal x,d,h
        if x<w:
            need(read(x,d)==letter,("letter",r,x,d,letter))
            writes[x-r,d-r] = chr(65+(ord(letter)-64)%21)
        h = (h+(1 if WORDS[0][ord(letter)-65]=="R" else -1))%4
        x,d = x+(0,1,0,-1)[h],d+(-1,0,1,0)[h]

    def mask(x,d,s):
        for j,v in enumerate(s):
            need(read(x,d-j)==v, ("contact",r,x,d-j))

    for r,kind in enumerate("MMMMMLS" if medium else "SLSLS",-5):
        x,d,h = 0,2,2
        crossing = defaultdict(list)
        steps = 0
        first = None
        while x<w:
            if x==w-1 and first is None:
                first = steps
            a = x
            step(read(x,d))
            steps += 1
            need(steps<100000,"duration")
            if x!=a:
                crossing[max(x,a)-r].append(d if h==1 else -d)
        need(first is not None and steps==first+2, "last pair")
        need(x==w and h==1 and d==(7 if kind=="S" else 6),"pose")
        for cut in boundaries(t):
            expected = [8,-9,8] if r%2 else [9,-8,7]
            if r>=0 and cut<=t//2-16:
                expected = [9+r]
            elif r==1:
                expected = [8]
            need(crossing[cut]==expected, ("cut",cut,r,crossing[cut]))
        print(mode,r,kind,"western moves",steps)
        b = w-(w%2)
        need(w%2==(kind!="S"), "edge parity")
        if kind!="S":
            need(read(b,8) in "KL","V")
            mask(b,7,"HG" if kind=="L" else "HGEEEE")
        if kind=="L":
            mask(b-3,6,"FE")
            mask(b-2,7,"JGE")
            mask(b-1,7,"HG")
        else:
            mask(b-1,6,"FE")
        # The eastern proof supplies X itself. Retain all western writes.
        x,d,h = b,7,3
        tape = {"S":"JGFEEH","M":"HKKKILLLJGFEEH","L":"HKKKILLLJGGHKHHILIIJJGFEEHJKMJ"}[kind]
        if kind!="S" and read(b,8)=="L":
            tape = "HLKKIMLL"+tape[8:]
        for letter in tape:
            need(b-3<=x<=w and 5<=d<=8,"cap site")
            step(letter)
        need((x,d,h)==(b+1,6,1),"cap end")
        w += kind!="M"
        r += 1
        for x in range(-1,w):
            writes[x-r,2-r] = "ACF"[x+1] if x<2 else "E"
    need(w==len(end[0]),"width")
    for z,line in enumerate(end,2):
        for x,v in enumerate(line):
            need(read(x,z)==v,("output",mode,x,z))
    print(mode,"input cells",len(used),"of",len(start)*len(start[0]))
    return used


if __name__=="__main__":
    for name in ("M","S"):
        prove(384,name)
