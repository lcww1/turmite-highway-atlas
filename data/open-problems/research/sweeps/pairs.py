"""Instrument epoch.cpp on the western approach before first landing at X."""
from pathlib import Path
s=Path(__file__).with_name('epoch.cpp').read_text()
def hook(mark,code):
    global s
    if s.count(mark)!=1:
        raise ValueError(mark)
    s=s.replace(mark,code+"\n"+mark)
hook('    long long mid=0,clock=0;', '    long long pairs=0, slow=0, minlead=100000000;')
hook('        auto start=work;', '        long long first=-1;')
hook('            need(u>=-1', '            if(u==W-1 && first<0)first=work;')
hook('        cap(type);','''        need(first>=0 && work==first+2,"last column");
        ++pairs;
        minlead=min(minlead,first-start);
        if(work-start>=10*W)++slow;
        need(work-start<62*W,"duration for 62");''')
hook('    cout<<p<<', '    cout<<p<<" "<<pairs<<" "<<minlead<<" "<<slow<<endl;return 0;')
print(s)
