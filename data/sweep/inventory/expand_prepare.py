"""Identify archived clocks for the turn-only and external rows and prepare literal replays."""
from pathlib import Path
from prepare import read
from collections import defaultdict
import sys,csv,gzip
def plan(root):
    base=root/'data'
    runs={r['rule']:r for r in read(base/'coverage/rules.csv')if r['status']in ('atlas','replay','external','repetition')}
    mc=defaultdict(list)
    for r in read(base/'coverage/evidence/mcnamara.csv'):
        if r['record']=='rectangle':mc[r['rule']].append(int(r['clock']))
    turnlogs={}
    for tag in ('spatial','volunteer'):
        path=base/'shape-review'/(tag+'-replays.csv.gz')
        with gzip.open(path,'rt')as f:
            for i,r in enumerate(csv.DictReader(f),2):turnlogs[path.name+':'+str(i)]=r
    candidates={}
    for w,r in runs.items():
        ref=r['replay_ref']
        if ref in turnlogs:
            t=turnlogs[ref]
            assert t['word']in (w,w.translate(str.maketrans('LR','RL')))
            assert t['published_period']==r['period']
            candidates[w]=(int(t['clock']),t)
        elif r['status']=='external':candidates[w]=(max(mc[w]),None)
    return runs,candidates
if __name__=='__main__':
    assert __debug__
    root,work=map(Path,sys.argv[1:])
    runs,candidates=plan(root)
    with (work/'tacks.in').open('w')as f:
        for w,(clock,t) in sorted(candidates.items()):
            r=runs[w]
            print(w,r['period'],r['dx'],r['dy'],clock,file=f)
    print(len(candidates),sum(t[0]for t in candidates.values()))
