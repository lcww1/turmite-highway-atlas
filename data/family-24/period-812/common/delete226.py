"""Generate the deletion search from angles226.cpp. Commands in delete226.md."""
from pathlib import Path
import sys
import csv
from functools import lru_cache
from collections import Counter
import angles226

HERE = Path(__file__).resolve().parent
src = (HERE/"angles226.cpp").read_text()


def change(a,b):
    global src
    if src.count(a)!=1:
        raise ValueError(a)
    src=src.replace(a,b)


def generate():
    global src
    change('#include <algorithm>', '''#include <algorithm>
#include <vector>
#include <set>''')
    change('bool certify(','''vector<string> pool;
uint64_t weight;
bool certify(''')
    change('        uint64_t weight = 1ull << (width - depth);','')
    change('int depth, uint64_t history) {','int depth, uint64_t history, int lo, int hi) {\n    weight = hi-lo;')
    src=src.replace('1ull << (width - depth)','weight')
    change("            for (int a : {3, 1}) {",'''            int split = partition_point(pool.begin()+lo,pool.begin()+hi,
                                        [depth](const string &s){return s[depth]=='L';}) - pool.begin();
            for (int a : {3, 1}) {
                int left = a==3 ? lo : split, right = a==3 ? split : hi;
                if(left==right) continue;''')
    change('branch(pos, h, t, depth + 1, history);','branch(pos, h, t, depth + 1, history, left, right);')
    change('int main() {', r'''
// Distinct subsequences use the earliest possible embedding of each prefix.
void extend(const string& w, size_t at, string& v){
    if (v.size()==165){
        pool.push_back(v);
        return;
    }
    for (char c : {'L','R'}){
        size_t j=w.find(c,at);
        if (j==string::npos || w.size()-j<165-v.size())continue;
        v.push_back(c);
        extend(w,j+1,v);
        v.pop_back();
    }
}
bool subsequence(const string& v,const string& w){
    size_t j=0;
    for(char c:w)
        if(c==v[j] && ++j==v.size())return true;
    return false;
}
int main() {''')
    src=src[:src.index("    string prefix;")] + r'''
    set<string> prior;
    string prefix;
    for(int i=0;i<5;i++){
        if(!(cin>>prefix) || prefix.size()!=148 || !prior.insert(prefix).second)return 6;
    }
    string parent;
    int source,part,parts;
    vector<string> earlier;
    for(int i=166;i<=170;i++){
        string w;
        if(!(cin>>w) || int(w.size())!=i)return 9;
        earlier.push_back(w);
    }
    while(cin>>source>>part>>parts>>parent){
        if(source<166 || source>170 || parent!=earlier[source-166])return 10;
        if(source!=int(parent.size()) || source<166 || source>170 ||
           parent.find_first_not_of("LR")!=string::npos || part<0 || part>=parts)return 7;
        width=165;
        prefix=parent.substr(0,63);
        pool.clear();
        extend(parent,63,prefix);
        if(!is_sorted(pool.begin(),pool.end()) || adjacent_find(pool.begin(),pool.end())!=pool.end())return 8;
        int total=pool.size();
        int lo=(int64_t)total*part/parts, hi=(int64_t)total*(part+1)/parts;
        auto end = remove_if(pool.begin()+lo,pool.begin()+hi,[&](const string &s){
            if(prior.count(s.substr(0,148)))return true;
            for(auto& w:earlier)if(int(w.size())<source && subsequence(s,w))return true;
            if ((s+s).find(s,1)<s.size())return true;
            return false;
        });
        int size=end-(pool.begin()+lo);
        rule=prefix+string(width-prefix.size(),'L');
        for(int j=0;j<cap;j++)rot[j]=rule[j%width]=='L'?3:1;
        counts.clear();
        steps=found=live=other=shorter=unresolved=0;
        if(size)branch(mid*side+mid,0,0,prefix.size(),0,lo,lo+size);
        if(size!=int(found+live+other+shorter+unresolved))return 5;
        cout<<source<<" "<<part<<" "<<parts<<" "<<total<<" "<<size<<" "<<found<<" "<<live
            <<" "<<shorter<<" "<<other<<" "<<unresolved<<" "<<steps;
        for(auto[k,v]:counts)cout<<" "<<k<<":"<<v;
        cout<<endl;

    }
}
'''
    print(src)


def query():
    for b in angles226.blocks():
        print(b)
    for w in angles226.seeds().values():
        print(w[:148])
    for w in sources():
        print(w)
    for w in sources():
        parts=16 if len(w)==170 else 1
        for i in range(parts):
            print(len(w),i,parts,w)




def require(b, detail):
    if not b:
        raise ValueError(detail)


def sources():
    with (HERE/"shorter.csv").open() as f:
        d={int(r['length']):r['rule'] for r in csv.DictReader(f) if r['order']=='226'}
    prefix=("L"*9+"RL")*5+"L"*8
    for m in range(166,171):
        require(len(d[m])==m and d[m].startswith(prefix),m)
    return [d[i] for i in range(166,171)]


def weights():
    pool=sources()
    base=pool[0][:63]
    # Only periods 11, 33 and 55 can reproduce the forced prefix.
    periods=[i for i in range(1,165) if 165%i==0 and base[i:]==base[:-i]]
    require(periods==[11,33,55],periods)
    power=base[:11]*15
    require(power[:63]==base,"forced periodic continuation")
    prior={w[:148] for w in angles226.seeds().values()}

    @lru_cache(None)
    def count(rest,k):
        if not rest:return 0
        if k==0:return 1
        return sum(count(tuple(s[i+1:] for s in rest
                               if (i:=s.find(c))>=0 and len(s)-i>=k),k-1) for c in "LR")

    def union(words,head):
        rest=[]
        for w in words:
            for c in head:
                if c not in w:break
                w=w[w.index(c)+1:]
            else:
                rest.append(w)
        return count(tuple(rest),165-len(head))

    before=0
    for i,w in enumerate(pool):
        words=pool[:i+1]
        require(not union(words,power),"proper power present")
        n=union(words,base)
        linked=sum(union(words,q) for q in prior)
        new=n-linked-before
        yield len(w),union([w],base),n,linked,new
        before=n-linked


def check():
    rows=iter((HERE/"delete226.txt").read_text().splitlines())
    total=Counter()
    labels=Counter()
    for m,raw,n,linked,new in weights():
        c=Counter()
        slices=16 if m==170 else 1
        for i in range(slices):
            row=next(rows).split()
            require(list(map(int,row[:4]))==[m,i,slices,raw],(m,i))
            size,hits,live,short,other,guards,steps=map(int,row[4:11])
            require(guards==hits==0 and size==live+short+other,"coverage")
            groups={int(k):int(v) for k,v in (z.split(":") for z in row[11:])}
            require(sum(groups.values())==other and all(0<=k<280 and k!=226 for k in groups),groups)
            c.update(size=size,clock=live,lag564=short,lag812=other,steps=steps)
            labels.update(groups)
        require(c["size"]==new,m)
        total.update(c)
        print(m,raw,n,linked,new,c["clock"],c["lag564"],c["lag812"])
    require(next(rows,None) is None,"extra rows")
    print(dict(total))
    print(len(labels),labels.most_common(5))


def early():
    print(sources()[0][:63])
    for b in angles226.blocks()[:280]:
        print(b)


def short_input():
    from itertools import product
    for b in angles226.blocks():
        print(b)
    base=sources()[0][:63]
    for m in range(72,82):
        for bits in product("LR",repeat=m-78 if m>=80 else 0):
            print(m,m,base+"".join(bits))


def short_check():
    from itertools import product
    records=iter((HERE/"short226.txt").read_text().splitlines())
    base=sources()[0][:63]
    for m in range(72,82):
        c=Counter()
        for bits in product("LR",repeat=m-78 if m>=80 else 0):
            row=next(records).split()
            w=base+"".join(bits)
            require(row[:2]==[str(m),w],"prefix")
            hits,live,short,other,guards,steps=map(int,row[2:8])
            require(guards==hits==0 and (live+short+other)==1<<(m-len(w)),"coverage")
            groups={int(k):int(v) for k,v in (z.split(":") for z in row[8:])}
            require(sum(groups.values())==other and 226 not in groups,groups)
            c.update(clock=live,lag564=short,lag812=other,steps=steps)
        print(m,1<<(m-63),c["clock"],c["lag564"],c["lag812"],c["steps"])
    require(next(records,None) is None,"extra short records")


def short_code():
    change("width < 165 || width > 200 || prefix.size() < 145",
           "width < 72 || width > 81 || prefix.size() < 63")
    print(src,end="")


if __name__=='__main__':
    tasks={"--input":query, "--check":check, "--early":early, "--short-input":short_input,
           "--short-check":short_check, "--short":short_code}
    if len(sys.argv)==1:
        generate()
    else:
        tasks[sys.argv[1]]()
