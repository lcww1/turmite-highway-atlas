"""Use the archived validators verbatim except for a one-worker queue."""
from pathlib import Path
import concurrent.futures
import runpy
import sys
from functools import partial
import time
root = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root/'tools'))
import replay_sheet
replay_sheet.ThreadPoolExecutor = lambda max_workers: concurrent.futures.ThreadPoolExecutor(max_workers=1)
for name in sys.argv[2:] or ['sixteen', 'fifteen']:
    entry = root/'tools'/('verify_'+name+'.py')
    sys.argv = [str(entry), '--blank']
    start = time.monotonic()
    print("Starting",name,flush=True)
    runpy.run_path(str(entry),run_name='__main__')
    print("Finished",name,round(time.monotonic()-start,2),"seconds",flush=True)
