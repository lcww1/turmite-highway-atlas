"""Transfer a fixed suffix to seven references without changing the retained letters."""
from pathlib import Path
from ledger1212 import table
import sys,re
def source(d,q):
    label=q['source'][5:]
    p=label.split('x')[0]
    if p.startswith('Min'):
        ns='Six'+p
        parent=d
    else:
        ns='Six'+p
        parent=d.parent/'period-1132'
    old='Extend'+p if not p.startswith('Min') else 'Next'+p
    s=(parent/(ns+'.lean')).read_text()
    name='Seven'+label
    add='Next'+label
    tail=q['rule'][105:]
    length=int(re.search(r'def bound .*?6\*n-3\+(\d+)',s)[1])
    s='import '+ns+'\nimport '+add+'\n'+s.replace('six different','seven different').replace('namespace '+ns,'namespace '+name)
    s=s[:s.index('def suffix')]+'def suffix := Lift.literal '+str(len(tail)-1)+' '+str([i for i,l in enumerate(tail) if l=='R'])+s[s.index('\ndef bound'):]
    s=s.replace('6*n-3+'+str(length),'6*n-3+'+str(len(tail))).replace('List.range 120','List.range 125')
    s=re.sub(r'theorem unchanged : Agrees .*? :=',f'theorem unchanged : Agrees {ns}.suffix suffix {length} :=',s)
    assert f'Agrees {ns}.suffix suffix {length}' in s
    t=s[s.index('theorem at17'):s.index('end '+ns)]
    oldTime=re.search(r'\.split (\d+) ',t)[1]
    t=t.replace(old,add).replace('at17','at18').replace('common 17','common 18').replace(oldTime,q['time']).replace('1292','1372').replace(' '+str(length+99)+' :=',' '+q['threshold']+' :=')
    t=re.sub(r'1372 \(-?2,-?2\) := by','1372 ('+q['dx']+','+q['dy']+') := by',t)
    return s[:s.index('end '+ns)]+t+'end '+name+'\n'
if __name__=='__main__':
 d=Path(sys.argv[1])
 for q in table(d/'seventh.csv'):
    Path('Seven'+q['source'][5:]+'.lean').write_text(source(d,q))
