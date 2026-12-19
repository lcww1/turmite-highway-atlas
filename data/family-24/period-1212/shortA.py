"""Carry A from the 205 retained choices through a minimum entrance at seventeen."""
from pathlib import Path
import re,sys
from ledger1212 import table
def source(d,q):
    t=(d.parent/'period-1132'/'SixA.lean').read_text()
    label=q['source'][5:]
    s=t.replace('SixA','Six'+label).replace('ExtendA','Next'+label)
    tail=q['rule'][99:]
    assert tail[:205]==table(d.parent/'period-1132/sixth.csv')[0]['rule'][99:304]
    s=s[:s.index('def suffix')]+'def suffix := Lift.literal '+str(len(tail)-1)+' '+str([j for j,c in enumerate(tail)if c=='R'])+s[s.index('\ndef bound'):]
    s=s.replace('6*n-3+240','6*n-3+'+str(len(tail))).replace('386118',q['time']).replace('339 :=',q['threshold']+' :=')
    s=re.sub(r'1292 \(-?2,-?2\) := by','1292 ('+q['dx']+','+q['dy']+') := by',s)
    return s
if __name__=='__main__':
 d=Path(sys.argv[1])
 for q in table(d/'minimum.csv'):Path('Six'+q['source'][5:]+'.lean').write_text(source(d,q))
