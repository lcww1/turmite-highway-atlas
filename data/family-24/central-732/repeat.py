"""Optional full discovery replay. Run in a fresh parent directory on macOS."""
from pathlib import Path
from ledger import table,data,build
from near_report import nearby
import os,sys,subprocess,shutil
src=Path(__file__).resolve().parent
base=src.parent/'period-732'
def run(*cmd,**kw):subprocess.run(cmd,check=True,**kw)
def check(raw,dest):
    build(raw,src,dest)
    for name in ['nearby','touch']:nearby(raw,dest,name)
    for file in ('search','profiles','sources','nearby_profiles','touch_profiles'):
        p=file+'.csv'
        assert (src/p).read_bytes()==(dest/p).read_bytes(),p
def repeat(root,workers):
    root.mkdir()
    os.chdir(root)
    raw=Path('work')
    raw.mkdir()
    for f in ['targets10.txt','sample.py','scan.py','edges.py','rescreen.py']:shutil.copyfile(base/f,f)
    shutil.copyfile(src.parent/'period-652/targets9.txt','targets9.txt')
    for f in ['branches.py','nearby.py','focus.csv','central.csv','last.csv','neighbours.csv','touch.csv']:shutil.copyfile(src/f,f)
    for n in ('10','9'):
        for f,to in [('paired','pair'),('edge','edge')]:
            run('c++','-O3','-std=c++17','-DREF='+n,base/(f+'.cpp'),'-o',raw/(to+n))
    run('c++','-O3','-std=c++17',src/'survey.cpp','-o',raw/'survey')
    run('clang++','-O3','-std=c++17','-fobjc-arc','-framework','Metal','-framework','Foundation',base/'filter.mm','-o',raw/'filter')
    python=[sys.executable,'-B']
    names=[]
    for plan in table(src/'search.csv')+[dict(run='nearby',parameters='fork neighbours.csv 138 14 731 96000'),dict(run='touch',parameters='fork touch.csv 173 15 1749 125000')]:
        name=plan['run'];output=raw/name;mode,*args=plan['parameters'].split()
        print(name,flush=True)
        with (raw/(name+'.log')).open('x')as log:
            if mode=='fork':
                script='nearby.py'if name in ('nearby','touch')else 'branches.py'
                run(*python,script,name,*args,str(workers),stdout=log)
            else:
                start,power,clock=map(int,args)
                if mode=='metal':
                    output.mkdir()
                    with (output/'marks.tsv').open('x')as marks:
                        run(raw/'filter',str(start),str(1<<power),str(clock),'8192','168',stdout=marks)
                    run(*python,'rescreen.py',output,str(clock),str(workers),raw/'pair10','targets10.txt',stdout=log)
                else:
                    run(*python,'sample.py',raw/'pair10','targets10.txt',output,str(clock),str(workers),'10','88','0','31',str(start),str(start+(1<<power)),stdout=log)
                assert not any('edge ' in s for s in (raw/(name+'.log')).open())
                (output/'done').write_text(plan['parameters']+'\n')
        if name in ('nearby','touch'):
            with (raw/(name+'.survey')).open('x')as f:
                p=subprocess.Popen([raw/'survey'],stdin=subprocess.PIPE,text=True,stdout=f)
                for s in data(raw,name):p.stdin.write('9 '+s[4:])
                p.stdin.close();assert p.wait()==0
        elif name!='control644':names.append(name)
    run(*python,src/'run_survey.py',raw,*names)
    check(raw,raw)
if __name__=='__main__':
    assert __debug__
    repeat(Path(sys.argv[1]).resolve(),int(sys.argv[2]))
