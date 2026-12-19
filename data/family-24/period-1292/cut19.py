"""Shortest written versions of selected eight-reference histories."""
from pathlib import Path
import chain19,sys
from ledger1292 import table,write,cycle
def records(d):
    return table(d/'eighth.csv')
def listcuts(d):
    for q in records(d):
        name=q['source'][5:]
        tail=q['rule'][111:]
        for n in range(12,20):
            start=(('L'*(n-2)+'RL')*6)[:-3]
            full=start+tail
            first=next(k for k in range(1,len(full)+1) if cycle(full[:k],len(full))==full)
            short=full[:first]
            assert short not in (short*2)[1:-1]
            assert first>=len(start)+(len((d/f'p{name}n').read_text().strip())-111)
            yield dict(branch=name,n=n,period=80*n-68,required=len(full),removed=len(full)-first,written=first-len(start),rule=short)
def source(d,label):
    q=next(r for r in records(d) if r['source']=='eight'+label)
    rows=[r for r in listcuts(d)if r['branch']==label]
    count=rows[0]['written']
    assert len(rows)==8 and all(r['written']==count and r['removed']>0 for r in rows)
    t=chain19.source(d,q)
    z=f"""import Eight{label}
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
namespace Cut19{label}
open Reachability Eight{label}
set_option maxHeartbeats 0
set_option maxRecDepth 200000

def cut (n : Nat) : Word :=
  ⟨(List.range (6*n-3+{count})).map (bit n), by
    intro h
    have t := congrArg List.length h
    simp at t⟩
theorem length_cut (n : Nat) : (cut n).turns.length = 6*n-3+{count} := by simp [cut]
"""
    for n in range(12,20):
        b=t[t.index(f'theorem at{n}'):t.index(f'#print axioms at{n}')]
        b=b.replace(f'at{n} (k : Nat)',f'cut{n}').replace(f'common {n} k',f'cut {n}').replace(f'common {n} 0',f'cut {n}')
        b=b.replace('(preserves (by decide) a k)','a').replace('prim k (Completion.checked (by decide +kernel)) (by decide +kernel) (by decide)','Completion.checked (by decide +kernel)')
        z+='\n'+b+f'#print axioms cut{n}\n'
    return z+'end Cut19'+label+'\n'
labels=('C4','C1','A','C3','Min2x1','Min3x1','Min1x1')
if __name__=='__main__':
    d=Path(sys.argv[1])
    for label in labels:Path('Cut19'+label+'.lean').write_text(source(d,label))
    if len(sys.argv)>2:write(Path(sys.argv[2]),list(listcuts(d)))
