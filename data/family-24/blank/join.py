"""Join the complete build using the same pinned checkout as parts.py."""
from pathlib import Path
import subprocess
from parts import PARTS, TOTAL, STRIDE, env, header, part, digest

def compile_lean(module, save=False):
    lean = subprocess.check_output(['lake','env','which','lean'],text=True).strip()
    cmd = [lean, '-s', '131072', module+'.lean']
    if save:
        cmd.extend(['-o', module+'.olean'])
    subprocess.run(cmd, check=True, env=env())

def prepare():
    imports = []
    for i in range(PARTS):
        base = part(i)
        if Path(base+'.lean').read_text()!=header(i):
            raise ValueError('wrong source '+base)
        if digest(base+'.olean')!=Path(base+'.ok').read_text().strip():
            raise ValueError('changed object '+base)
        imports.append('import '+base.replace('/','.'))
    s = Path('BlankFive.lean').read_text()
    assert s.count('-- INSERT IMPORTS')==1
    Path('BlankProof.lean').write_text(s.replace('-- INSERT IMPORTS','\n'.join(imports)))

if __name__=='__main__':
    prepare()
    compile_lean('Endpoint', save=True)
    # The kernel checks all joins in this invocation. Avoid reserialising
    # the large intermediate expressions into another library object.
    compile_lean('BlankProof')
    print(f'Checked {PARTS} parts, {TOTAL} right turns and {PARTS-1} joins.')
