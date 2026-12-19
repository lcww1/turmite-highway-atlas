"""Optional full discovery replay in fresh scratch space on macOS."""
from pathlib import Path
import os,sys,subprocess,shutil
from ledger import table,build
src=Path(__file__).resolve().parent
base=src.parent/'period-732'
def run(*cmd,**kw):subprocess.run(cmd,check=True,**kw)
def check(raw,dest):
    build(raw,src,dest)
    for p in ('runs.csv','supply.csv'):assert (src/p).read_bytes()==(dest/p).read_bytes(),p
def repeat(root,workers):
    root.mkdir()
    os.chdir(root)
    raw=Path('work')
    raw.mkdir()
    for f in ['sample.py','scan.py','edges.py','paired.cpp','edge.cpp']:shutil.copyfile(base/f,f)
    for f in ['targets12.txt','campaign.py','rescreen.py','branches.py','focus.py','focus.cpp']:shutil.copyfile(src/f,f)
    for f in (src/'inputs').iterdir():shutil.copyfile(f,f.name)
    for f,to in [('paired','pair12'),('edge','edge12'),('focus','focus')]:
        run('c++','-O3','-std=c++17','-DREF=12','-DLANES=8',f+'.cpp','-o',raw/to)
    run('c++','-O3','-std=c++17',src/'survey.cpp','-o',raw/'survey12')
    run('clang++','-O3','-std=c++17','-fobjc-arc','-framework','Metal','-framework','Foundation',src/'filter.mm','-o',raw/'filter')
    python=[sys.executable,'-B']
    names=[]
    for plan in table(src/'runs.csv'):
        name=plan['run'];mode,*args=plan['parameters'].split()
        print(name,flush=True)
        if mode=='fork':
            with (raw/(name+'.log')).open('x')as log:
                script='focus.py'if int(plan['mask'])else 'branches.py'
                run(*python,script,name,*args,str(workers),stdout=log)
        else:
            start,bits,clock=args
            run(*python,'campaign.py',mode,str(workers),str(int(start)>>20),bits,clock,'1')
        if mode!='cpu':names.append(name)
    run(*python,src/'run_survey.py',raw,*names)
    check(raw,raw)
if __name__=='__main__':
    assert __debug__
    repeat(Path(sys.argv[1]).resolve(),int(sys.argv[2]))
