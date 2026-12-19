"""Exact primitive lengths for the particular recorded approaches."""
from pathlib import Path
import csv,sys
from ledger1132 import cycle,table,write

def primitive(s):return s not in (s+s)[1:-1]
def spectrum(row):
    B=int(row['B'])
    s=cycle(row['rule'],B)
    assert B==max(87,int(row['peak']))
    assert int(row['threshold'])==B+int(not primitive(s))
    short=[k for k in range(1,B+1) if primitive(s[:k]) and cycle(s[:k],B)==s]
    tail=B+1
    while tail-1 in short:tail-=1
    return dict(order=row['order'],width=B,earliest_contiguous=tail,
        isolated=' '.join(map(str,[j for j in short if j<tail])),
        shortest=min(short+[tail]),prefix=s)

def widths(root):
    data=[spectrum(r)for r in table(root/'fixed15.csv')]
    cap=max(r['earliest_contiguous']for r in data)
    common=[k for k in range(1,cap) if all(k>=r['earliest_contiguous'] or str(k)in r['isolated'].split() for r in data)]
    print('common',cap,common,'all from', [r['order']for r in data if r['earliest_contiguous']==cap])
    return data
if __name__=='__main__':
    root=Path(sys.argv[1])
    write(root/'lengths.csv',widths(root))
