"""Generate a joint theorem without altering any earlier choice."""
from pathlib import Path
import csv,sys,re
def source(d,q):
    p=q['source'][5:]
    ns,old,length={'A':('Top180','Case180x1',205),'B':('Top181','Case181x1',206),'C':('Twin','Case181x2',206)}[p[0]]
    name='Six'+p
    add='Extend'+p
    tail=q['rule'][99:]
    s=(d.parent/'period-1052'/(ns+'.lean')).read_text()
    s='import '+ns+'\nimport '+add+'\n'+s.replace('five different','six different').replace('namespace '+ns,'namespace '+name)
    s=s[:s.index('def suffix')]+'def suffix := Lift.literal '+str(len(tail)-1)+' '+str([i for i,l in enumerate(tail) if l=='R'])+s[s.index('\ndef bound'):]
    s=s.replace('6*n-3+'+str(length),'6*n-3+'+str(len(tail))).replace('List.range 112','List.range 120')
    s=re.sub('Agrees (Short|Four).suffix suffix 18[01]',f'Agrees {ns}.suffix suffix {length}',s)
    assert f'Agrees {ns}.suffix suffix {length}' in s
    t=s[s.index('theorem at16'):s.index('end '+ns)]
    oldTime=re.search(r'\.split (\d+) ',t)[1]
    t=t.replace(old,add).replace('at16','at17').replace('common 16','common 17').replace(oldTime,q['time']).replace('1212','1292').replace(' '+str(length+93)+' :=',' '+q['threshold']+' :=').replace('(-2,2) := by','('+q['dx']+','+q['dy']+') := by')
    return s[:s.index('end '+ns)]+t+'end '+name+'\n'
if __name__=='__main__':
 d=Path(sys.argv[1])
 for q in list(csv.DictReader((d/'sixth.csv').open()))+list(csv.DictReader((d/'extra.csv').open())):
    Path('Six'+q['source'][5:]+'.lean').write_text(source(d,q))
