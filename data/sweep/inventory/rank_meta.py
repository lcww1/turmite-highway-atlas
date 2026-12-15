"""The independent solver receives its starting pose directly from each archived trace."""
import csv,sys,zipfile
from pathlib import Path
root,work=map(Path,sys.argv[1:])
for d in ['sixteen','fifteen']:
    base=root/'data'/d
    rows={r['rule']:r for r in csv.DictReader((base/'certificates.csv').open())}
    with (work/(d+'.in')).open() as inp,(work/(d+'.meta')).open('w') as out,zipfile.ZipFile(base/'evidence.zip') as z:
        for line in inp:
            w=line.split()[0]; row=rows[w]
            if int(row['period'])>100000:
                shape=z.read(w+'/meta.txt').decode().split()[11:14]
            else:
                shape=z.read(w+'/trace.csv').decode().splitlines()[1].split(',')[1:4]
            print(w,row['period'],row['dx'],row['dy'],*shape,row['edges_per_repeat'],file=out)

