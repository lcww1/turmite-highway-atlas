"""The other minimum unwrapped continuation after the 181-letter prefix."""
from pathlib import Path
from five import source
from proof1052 import label
import csv,sys
def twin(d):
    records=list(csv.DictReader((d/'more181.csv').open()))
    r=records[1]
    assert len(r['rule'])==299 and r['order']=='554'
    return source(d,r).replace('Plus181',label(r)).replace('Five181','Twin')
if __name__=='__main__':Path('Twin.lean').write_text(twin(Path(sys.argv[1])))
