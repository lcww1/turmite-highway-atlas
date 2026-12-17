"""Compare the reduced c=3 detector with every positive at eight.

Compile gate.cpp first. A batch deadline is the largest required clock
rounded up to the first odd number strictly greater than the clock. The
program seeks the two-block entry 75 moves after the reduced position.
"""
import sys,subprocess,hashlib
from pathlib import Path
from collections import Counter,defaultdict
import approach,targets

def panel():
    rows=[]
    for d in targets.splits(8):
        g=approach.history(8,d,'reduced') if d[2]==3 else Counter()
        for k in range(-6,7):
            rows.append(' '.join(str(g[x,x+k]) for x in range(-5,6)))
    return '\n'.join(rows)+'\n'

def compare(exe,src):
    assert (src/"gate8.txt").read_text()==panel()
    data={}
    for q in approach.table(src/"proposals.csv"):
        if len(q["rule"])<=53:continue
        w=q["rule"]
        s="hit "+" ".join(q[k] for k in ["rule","time","index","x","y","heading"])
        assert w not in data or data[w]==s
        data[w]=s
    by=defaultdict(list)
    for w,line in sorted(data.items()):
        by[(int(line.split()[2])//10000+1)*10000+1].append(w)
    all_hits=[]
    for end,words in sorted(by.items()):
        expected=[data[w]for w in words if int(data[w].split()[3])%7==3]
        p=subprocess.run([exe,src/"gate8.txt",str(end)],input="".join(w+"\n" for w in words),
                         capture_output=True,text=True,check=True)
        seen=[s for s in p.stdout.splitlines() if s.startswith("hit ")]
        assert not any(s.startswith("edge ") for s in p.stdout.splitlines())
        assert expected==seen and int(p.stderr.split()[0])==len(words)
        all_hits+=seen
    return len(data),len(all_hits),hashlib.sha256("".join(s+"\n" for s in all_hits).encode()).hexdigest()

if __name__=="__main__":
    assert __debug__
    print(*compare(Path(sys.argv[1]).resolve(),Path(__file__).resolve().parent))
