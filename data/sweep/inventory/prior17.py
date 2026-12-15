"""Compare the exact starting word against the three archived volunteer assignments."""
from pathlib import Path
import gzip,itertools,hashlib,json,sys
from bands import U
def verify(atlas, files):
    records=json.loads((atlas/'data/coverage/evidence/sources.json').read_text())
    assignment=[]
    number=int(U.translate(str.maketrans("LR","10"))[::-1],2)
    assert number==130123
    for f,key in zip(files,("200M.csv.gz","500M.csv.gz","510M.csv.gz","highways.csv.gz"),strict=True):
        info=records[key]
        assert hashlib.sha256(f.read_bytes()).hexdigest()==info["sha256"]
        print(info["url"],info["sha256"])
        if key.startswith("highways"):
            with gzip.open(f,'rt') as stream:
                for row in stream:
                    if int(row.split()[0]) in assignment:
                        print("Descriptor",row.strip())
        else:
            with gzip.open(f,'rt') as stream:
                row=next(itertools.islice(stream,number-1,None))
                assignment.append(int(row))
                print("Volunteer",number,"identifier",int(row))
if __name__=='__main__':
    verify(Path(sys.argv[1]),list(map(Path,sys.argv[2:])))

