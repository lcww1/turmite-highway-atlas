"""Emit a variant of fresh.cpp measuring crossing maxima at depths one and two."""
from pathlib import Path

source = Path(__file__).with_name('fresh.cpp').read_text()
def replace(old, new):
    global source
    if source.count(old) != 1:
        raise ValueError(old)
    source = source.replace(old, new)

replace('uint8_t n=0;', 'uint8_t n=0; int one=0, two=0;')
replace('if(fresh[locations[j]-1]==q)return;', '''State& old=fresh[locations[j]-1];
        if(old==q){
            old.one=max(old.one,q.one);
            old.two=max(old.two,q.two);
            return;
        }''')
replace('lateral,K;', 'lateral,K,peak1,peak2;')
replace('int hi) {', 'int hi,int one,int two) {')
replace('max(hi,shift+p.n));', 'max(hi,shift+p.n),one+p.one,two+p.two);')
replace('++t;', '''++t;
        if(x==1 && d==1) ++one;
        if(x==2 && d==1) ++two;''')
replace('++hits;', '++hits; peak1=max(peak1,one); peak2=max(peak2,two);')
replace('State q;', 'State q; q.one=one; q.two=two;')
replace('depth,lateral"', 'depth,lateral,one,two"')
replace('lateral=0;', 'lateral=peak1=peak2=0;')
replace('k-1,B,B);', 'k-1,B,B,0,0);')
replace('<<lateral<<endl;', "<<lateral<<','<<peak1<<','<<peak2<<endl;")
print(source, end='')
