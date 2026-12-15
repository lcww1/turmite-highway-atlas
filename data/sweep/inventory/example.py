#!/usr/bin/env python3
"""Generate one of 79,546 witnesses, including a minimum start."""
from pathlib import Path
import argparse,gzip,json
from family import play,verify,PREFIX
from splice import certify,trace
def sample(number,word,orders):
    if not word or set(word)-set('LR')or not (word*9).startswith(PREFIX[:9]):
        raise ValueError('The infinite word must start with LLRLRRLLL')
    with gzip.open(orders,'rt') as source:
        for line in source:
            route,added,h,turns=line.split()
            if int(route)==number:break
        else:raise ValueError('Order index outside 1–79546')
    assert trace(turns,int(h))[-1]==(-2,2,int(h))
    s,j,drift,seed,prices=certify(turns)
    assert turns==s
    rec=dict(source=word,period=len(s),phase=j,minimum=len(seed),ties=prices.count(len(seed)),maximum=max(prices),
             required=9,dx=drift[0],dy=drift[1],turns=s)
    cycle=s[j:]+s[:j]
    assert verify(rec)==(cycle,seed,drift,9)
    pose,_=play(cycle,seed,word,2*len(s))
    assert pose==(2*drift[0],2*drift[1],0)
    return dict(id=number,uses_added_line=bool(int(added)),word=word,period=len(s),phase=j,turns=cycle,
                origin=[0,0],heading=0,displacement=list(drift),minimum=len(seed),
                cells=[[x,y,c]for (x,y),c in sorted(seed.items())])
if __name__=='__main__':
    assert __debug__
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('orders',type=Path)
    arg.add_argument('number',type=int)
    arg.add_argument('--word',default=PREFIX[:7])
    args=arg.parse_args()
    print(json.dumps(sample(args.number,args.word,args.orders),separators=(',',':')))

