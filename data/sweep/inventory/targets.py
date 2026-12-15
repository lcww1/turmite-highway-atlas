"""Check the third pair of independent minima. Export the three universal starts."""
from pathlib import Path
from prepare import read,write
from bands import A,B,U
import sys
assert __debug__
work,out=map(Path,sys.argv[1:])
folder=out/'extension'
case,=read(folder/'audit.csv')
route,=read(folder/'route.csv')
for k in case.keys() & route.keys():assert case[k]==route[k]
a=read(folder/'seeds.csv')
b=read(folder/'recovered.csv')
def seed(r):return (r['x'],r['y'],r['colour'],r['choices'])
assert {seed(r)for r in a}=={seed(r)for r in b}
assert len(a)==len(b)==len({(r['x'],r['y'])for r in a})==int(case['turn_min'])
w=U
common=read(folder/'common.csv')
assert {(r['x'],r['y'])for r in common}=={(r['x'],r['y'])for r in a}
assert len(common)==len(a)
common=[dict(x=int(r['x']),y=int(r['y']),colour=int(r['colour']),remaining_visits=int(r['required_visits'])) for r in common]
write(out/'seed-17.csv',sorted(common,key=lambda r:(r['x'],r['y'])))
slots=read(folder/'visits.csv')
assert sum(int(r['visits'])*int(r['site_classes']) for r in slots)==int(case['period'])
assert sum(int(r['site_classes']) for r in slots)==int(case['site_orbits'])
assert max(int(r['visits']) for r in slots)==int(case['peak_visits'])==22
rows=sorted(read(out/'giants.csv')+[dict(case,**route)],key=lambda r:len(r['word']))
write(out/'three.csv',rows)
with (work/'tracks.txt').open('w') as f:
    for row,w,key in zip(rows,[A,B,U],['fifteen','sixteen','seventeen']):
        seed=read(out/f'seed-{len(w)}.csv')
        assert row['word']==w and len(seed)==int(row['turn_min'])
        assert max(int(r['colour']) for r in seed)<15
        assert max(int(r['colour'])+int(r['remaining_visits']) for r in seed)<=17
        tags=(work/(key+'.meta')).read_text().splitlines()[0].split()
        assert tags[0]==w
        print(w,row['period'],row['turn_phase'],row['norm_dx'],row['norm_dy'],len(seed),row['full'],*tags[4:7],file=f)
        for r in seed:
            print(r['x'],r['y'],r['colour'],r['remaining_visits'],file=f)
s=(U*2)[:22]
assert [i for i in range(1,23) if (s[:i]*22)[:22]==s]==[17,22]
obstruct=[]
for w in (A,B):
    for word in (w,w.translate(str.maketrans('LR','RL'))):
        for start in range(len(w)):
            turns=(word*3)[start:start+22]
            j=next(i for i in range(22)if turns[i]!=s[i])
            obstruct.append(dict(word=word,colour=start,history=turns,common_length=j,visit=j+1,required=s[j],actual=turns[j]))
write(folder/'shorter.csv',obstruct)
