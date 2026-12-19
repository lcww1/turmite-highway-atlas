from pathlib import Path
import csv,sys
def source(d,r):
    size=int(r["parent"])
    past=d.parent/'period-972'
    ns,mod,time,B=('Short','Branch1','217575','267') if size==180 else ('Four','Shared15x265','231227','268')
    name='Five'+str(size)
    tail=r['rule'][93:]
    s=(past/(ns+'.lean')).read_text()
    s='import '+ns+'\nimport Plus'+str(size)+'\n'+s.replace('four different','five different').replace('namespace '+ns,'namespace '+name)
    s=s[:s.index('def suffix')]+'def suffix := Lift.literal '+str(len(tail)-1)+' '+str([i for i,q in enumerate(tail) if q=='R'])+s[s.index('\ndef bound'):]
    s=s.replace('6*n-3+'+str(size),'6*n-3+'+str(len(tail))).replace('Shared.suffix suffix 152',ns+'.suffix suffix '+str(size)).replace('List.range 92','List.range 112')
    t=s[s.index('theorem at15'):s.index('end '+ns)]
    t=t.replace(mod,'Plus'+str(size)).replace('at15','at16').replace('common 15','common 16').replace(time,r['time']).replace('1132','1212').replace(' '+B+' :=',' '+r['threshold']+' :=').replace('(2,2) := by','('+r['dx']+','+r['dy']+') := by')
    return s[:s.index('end '+ns)]+t+'end '+name+'\n'
if __name__=='__main__':
    d=Path(sys.argv[1])
    for r in csv.DictReader((d/'fifth.csv').open()):
        Path('Five'+r['parent']+'.lean').write_text(source(d,r))
