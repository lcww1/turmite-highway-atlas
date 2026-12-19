"""Transfer a fixed suffix to eight references without changing the retained letters."""
from pathlib import Path
from ledger1292 import table
import sys,re
def source(d,q):
    label=q['source'][5:]
    ns='Seven'+label
    parent=d.parent/'period-1212'
    old='Next'+label
    s=(parent/(ns+'.lean')).read_text()
    name='Eight'+label
    add='Nineteen'+label
    tail=q['rule'][111:]
    length=int(re.search(r'def bound .*?6\*n-3\+(\d+)',s)[1])
    s='import '+ns+'\nimport '+add+'\n'+s.replace('seven different','eight different').replace('namespace '+ns,'namespace '+name)
    s=s[:s.index('def suffix')]+'def suffix := Lift.literal '+str(len(tail)-1)+' '+str([i for i,l in enumerate(tail) if l=='R'])+s[s.index('\ndef bound'):]
    s=s.replace('6*n-3+'+str(length),'6*n-3+'+str(len(tail))).replace('List.range 125','List.range 132')
    s=re.sub(r'theorem unchanged : Agrees .*? :=',f'theorem unchanged : Agrees {ns}.suffix suffix {length} :=',s)
    assert f'Agrees {ns}.suffix suffix {length}' in s
    t=s[s.index('theorem at18'):s.index('end '+ns)]
    oldTime=re.search(r'\.split (\d+) ',t)[1]
    t=t.replace(old,add).replace('at18','at19').replace('common 18','common 19').replace(oldTime,q['time']).replace('1372','1452').replace(' '+str(length+105)+' :=',' '+q['threshold']+' :=')
    t=re.sub(r'1452 \(-?2,-?2\) := by','1452 ('+q['dx']+','+q['dy']+') := by',t)
    return s[:s.index('end '+ns)]+t+'end '+name+'\n'
if __name__=='__main__':
 d=Path(sys.argv[1])
 for q in table(d/'eighth.csv'):
    Path('Eight'+q['source'][5:]+'.lean').write_text(source(d,q))
