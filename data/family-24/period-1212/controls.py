"""Positive controls for the reversible search, using published entrances."""
from pathlib import Path
from ledger1212 import table
import subprocess
def check(folder,prog,clock):
    cases=table(folder/'sixth.csv')+table(folder/'extra.csv')
    for r in cases:
        w=r['rule']
        if len(w)!=331:continue
        tail=w[304:]
        j=int(tail[:7].translate({76:48,82:49}),2)
        answer=subprocess.check_output([prog,'27','20',str(j),'1','208'],input=w[:304]+'\n',text=True)
        li=[s.split()for s in answer.splitlines()if s.startswith('defer ')]
        (hit,t),=[(a,t)for _,a,t in li if tail.startswith(a)]
        assert int(t)<=int(r['time'])
        text=subprocess.check_output([clock,'targets17.txt','600000',str(27-len(hit))],text=True,input=w[:304]+hit+'\n')
        assert 'hit '+w+' '+r['time']+' ' in text
        print(r['source'][5:],len(hit),t,r['time'],flush=True)
if __name__=='__main__':
    import sys
    check(Path(sys.argv[1]),'work/front','work/tree17')
