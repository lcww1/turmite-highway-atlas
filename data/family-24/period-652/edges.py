"""Sparse reruns for discovery batches. See replicate.py for the driver."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess
def rerun(folder,n,limit,workers,exe,tbl):
 words=[line.split()[1] for p in sorted(folder.glob('*.txt'),key=lambda p:int(p.stem)) for line in p.read_text().splitlines() if line.startswith('edge ')]
 assert len(set(words))==len(words)
 def test(chunk):
    s=subprocess.run([exe,tbl,str(limit)],input=''.join(w+'\n'for w in chunk),capture_output=True,check=True,text=True)
    assert s.stderr.strip()==f'tested {len(chunk)}'
    return s.stdout
 with ThreadPoolExecutor(workers)as pool:
    extra="".join(pool.map(test,[words[i:i+32] for i in range(0,len(words),32)]))
 print(folder.name,len(words),len(extra.splitlines()),flush=True)
 (folder/'checked.out').write_text(extra)
 return len(words),extra
