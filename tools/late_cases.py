"""Generate Lean declarations from the positive traces. Regenerate from this package's root."""
import csv
import sys
radeon = sys.argv[1:] == ['--radeon-twelve']
deep = sys.argv[1:] == ["--radeon-ten"]
assert deep or radeon or not sys.argv[1:]
folder = 'radeon-ten' if deep else 'radeon-twelve' if radeon else 'late-twelve'
module = 'RadeonTen' if deep else 'RadeonTwelve' if radeon else 'LateTwelve'
from pathlib import Path
data=Path(__file__).resolve().parents[1]/'data'
out=data/'frontier/lean'
(out/'Cases').mkdir(exist_ok=True)
def balanced(ls):
 if len(ls)==1:return ls[0]
 m=len(ls)//2
 return '(Zone.Leg.append '+balanced(ls[:m])+' '+balanced(ls[m:])+')'
def prepare(row):
 word=row['rule']
 dx,dy,p,t=[int(row[s]) for s in ('dx','dy','least_period','full_onset')]
 trace=list(csv.DictReader((data/'traces'/(word+'.csv')).open()))
 events=[tuple(int(r[k]) for k in ('x','y','incoming_heading','read')) for r in trace]
 assert len(events)==p
 x0=min(z[0] for z in events); y0=min(z[1] for z in events)
 W=max(z[0] for z in events)-x0+1; H=max(z[1] for z in events)-y0+1
 def inside(x,y):return 0<=x-x0<W and 0<=y-y0<H
 def slot(x,y):return x-x0+W*(y-y0)
 # First reads determine the entrance colours at departures. A cell on a ray
 # with no departure must carry the previous site's entrance colour.
 initial={};final={}
 for x,y,h,c in events:
  initial.setdefault((x,y),c)
  final[x,y]=(c+1)%len(word)
 for x,y in list(initial):
  while inside(x,y):
   a,b=x+dx,y+dy
   if not inside(a,b):
    assert initial[x,y]==0
    break
   if (a,b) in final:
    assert initial[x,y]==final[a,b]
    break
   if (a,b) in initial:
    assert initial[a,b]==initial[x,y]
    break
   initial[a,b]=initial[x,y]
   x,y=a,b
 mask=sum(1<<slot(*z) for z in initial)
 code=sum(c<<(8*slot(*z)) for z,c in initial.items())
 letters=','.join('.left' if u=='L' else '.right' for u in word)
 ns='TurmiteLean.Highways.Frontier.'+word
 lines=['import Propagation','',f'namespace {ns}','set_option maxRecDepth 32768','set_option maxHeartbeats 32000000','',
 f'def band : Zone := ⟨⟨{x0},{y0},{W},{H}⟩,0x{mask:x},⟨[{letters}],by decide⟩,({dx},{dy})⟩',
 f'def clock : Nat := {t}',f'def period : Nat := {p}','']
 def snap(i,x,y,h,packed):
  h=['north','east','south','west'][h]
  lines.append(f'def a{i} : Packed := ⟨({x},{y}),.{h},0x{packed:x}⟩')
 stops=[];size=64
 for i,(x,y,h,c) in enumerate(events):
  if i%size==0:
   snap(i,x,y,h,code);stops.append(i)
  b=8*slot(x,y)
  assert ((code>>b)&255)%len(word)==c and ((code>>b)&255)<255
  code+=1<<b
 x,y,h,_=events[0];snap(p,x+dx,y+dy,h,code);stops.append(p)
 legs=[]
 for i,j in zip(stops,stops[1:]):
  lines.append(f'theorem part{i} : band.Leg a{i} a{j} {j-i} := Zone.leg (by decide +kernel)')
  legs.append(f'part{i}')
 lines += ['',f'theorem onePeriod : band.Leg a0 a{p} period :=', '  '+balanced(legs),
 f'theorem closes : band.checked a0 a{p} = true := by decide +kernel',
 'theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=',
 '  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)',
 '    (by decide +kernel) (by decide +kernel) hit',
 'theorem prepared : band.Tail period (band.expand a0) :=',
 '  continuation _ (Zone.prepared band a0)',
 'theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :',
 '    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =',
 '      translate band.drift k (orbit band.word (clock+j)).observe :=',
 '  Zone.fromBlank continuation hit',
 'end '+ns, '#print axioms '+ns+'.prepared','#print axioms '+ns+'.blank_if_entry','']
 (out/'Cases'/(word+'.lean')).write_text('\n'.join(lines))
 return 'import Cases.'+word
imports=[prepare(r) for r in csv.DictReader((data/folder/'records.csv').open())]
(out/(module+'.lean')).write_text('\n'.join(imports)+'\n')
print(len(imports),'cases generated')
