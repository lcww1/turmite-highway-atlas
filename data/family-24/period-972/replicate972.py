"""Optional CPU tree census and sampled macOS runs, in empty scratch directories."""
from pathlib import Path
import os,sys,subprocess,shutil
from ledger972 import table,build
src=Path(__file__).resolve().parent
base=src.parent/'period-732'
def run(*cmd,**kw):subprocess.run(cmd,check=True,**kw)
def tree(raw,workers):
    root=table(src/'fourth.csv')[0]['rule'][:239]
    (raw/'p15').write_text(root+'\n')
    sys.path.insert(0,str(base))
    import targets
    Path('targets15.txt').write_text(targets.table(15))
    for f,to in [('tree','tree15'),('resolve','resolve')]:
        run('c++','-O3','-std=c++17','-DREF=15',src/(f+'.cpp'),'-o',raw/to)
    run(sys.executable,'-B',src/'census.py','28',str(workers))
    run(sys.executable,'-B',src/'forks15.py',raw,raw)
    for f in ('depth28.csv','hits28.txt','longer.csv','locked.csv','wins.txt'):
        assert (raw/f).read_bytes()==(src/f).read_bytes(),f
    run('c++','-O3','-std=c++17','-DLANES=8','-DREF=15',base/'paired.cpp','-o',raw/'pair15')
    run(sys.executable,'-B',src/'fourth.py','0','96','260000')
    assert any(s.startswith('hit '+table(src/'fourth.csv')[0]['rule'])for p in raw.glob('fourth-*')for s in p.read_text().splitlines())
def samples(raw,workers):
    for f in ['sample.py','scan.py','edges.py','paired.cpp','edge.cpp']:shutil.copyfile(base/f,f)
    for f in ['targets13.txt','campaign.py','rescreen.py','focus.py','focus.cpp','sprout.py']:shutil.copyfile(src/f,f)
    for f in (src/'inputs').iterdir():shutil.copyfile(f,f.name)
    for f,to in [('paired','pair13'),('edge','edge13'),('focus','focus')]:
        run('c++','-O3','-std=c++17','-DREF=13','-DLANES=8',f+'.cpp','-o',raw/to)
    for f,to in [('filter','filter'),('sprout','large')]:
        run('clang++','-O3','-std=c++17','-fobjc-arc','-framework','Metal','-framework','Foundation',src/(f+'.mm'),'-o',raw/to)
    python=[sys.executable,'-B']
    names=[]
    for plan in table(src/'runs.csv'):
        name=plan['run'];mode,*args=plan['parameters'].split()
        print(name,flush=True)
        if mode in ('fork','sprout'):
            with (raw/(name+'.log')).open('x')as log:
                if mode=='fork':run(*python,'focus.py',name,*args,str(workers),stdout=log)
                else:run(*python,'sprout.py',name,*args[:3],str(workers),*args[3:],stdout=log)
        else:
            start,bits,clock=args
            run(*python,'campaign.py',mode,str(workers),str(int(start)>>20),bits,clock,'1')
        names.append(name)
    write=__import__('ledger972').write
    write(raw/'runs.csv',build(raw,src,names))
    assert (raw/'runs.csv').read_bytes()==(src/'runs.csv').read_bytes()
if __name__=='__main__':
    assert __debug__ and sys.argv[1]in ('tree','samples')
    root=Path(sys.argv[2]).resolve()
    root.mkdir();os.chdir(root)
    raw=Path('work');raw.mkdir()
    (tree if sys.argv[1]=='tree'else samples)(raw,int(sys.argv[3]))
