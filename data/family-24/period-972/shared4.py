from pathlib import Path
import csv,sys
def source(d):
 old=d.parent/'period-892'
 def read(f):return list(csv.DictReader(f.open()))
 tail=read(d/'fourth.csv')[0]['rule'][87:]
 assert len(tail)==181 and tail[:152]==read(old/'chain.csv')[0]['rule'][75:]
 s=(old/'Shared.lean').read_text()
 s=s.replace('import Order265','import Shared\nimport Shared15x265\nimport Order265').replace('three different','four different').replace('namespace Shared','namespace Four')
 a=s.index('def suffix')
 s=s[:a]+'def suffix := Lift.literal 180 '+str([i for i,q in enumerate(tail)if q=='R'])+s[s.index('\ndef bound'):].replace('6*n-3+152','6*n-3+181')
 s=s.replace('theorem at12','theorem unchanged : Agrees Shared.suffix suffix 152 := CheckPrefix.sound (by decide +kernel)\n#print axioms unchanged\n\ntheorem at12')
 t=s[s.index('theorem at14'):s.index('end Shared')].replace('14','15').replace('Carry','Shared').replace('46650','231227').replace('1052','1132').replace('(2,-2)','(2,2)').replace(' 181 :=',' 268 :=')
 return s.replace('List.range 68','List.range 92').replace('end Shared',t+'end Four')
if __name__=='__main__':Path('Four.lean').write_text(source(Path(sys.argv[1])))
