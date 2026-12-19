"""Apply the same joint proof to a shortest successful unwrapped branch."""
import sys,csv
from pathlib import Path
from shared4 import source as four
def source(d):
    r=min(csv.DictReader((d/'branches.csv').open()),key=lambda z:(len(z['rule']),int(z['time'])))
    extension=r['rule'][87:]
    assert extension[:152]==next(csv.DictReader((d.parent/'period-892'/'chain.csv').open()))['rule'][75:]
    s=four(d)
    s=s[:s.index('def suffix')]+'def suffix := Lift.literal '+str(len(extension)-1)+' '+str([i for i,q in enumerate(extension)if q=='R'])+s[s.index('\ndef bound'):]
    s=s.replace('Shared15x265','Branch'+r['parent']).replace('6*n-3+181','6*n-3+'+str(len(extension))).replace('namespace Four','namespace Short').replace('end Four','end Short')
    j=s.index('theorem at15')
    return s[:j]+s[j:].replace('231227',r['time']).replace(' 268 :=',' '+r['threshold']+' :=').replace(' (2,2) := by',' ('+r['dx']+','+r['dy']+') := by')
if __name__=='__main__':Path('Short.lean').write_text(source(Path(sys.argv[1])))
