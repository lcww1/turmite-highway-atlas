"""Check the checkpoint base, first contact identity and elapsed times for word 1."""
import csv
from pathlib import Path
from handoff import WORDS, need, required, state
from east import base

HERE = Path(__file__).resolve().parent
word = WORDS[0]
model = [line.split() for line in (HERE/"dyad.in").read_text().splitlines()]


def rows(p):
    need(len(model)==12 and p>=384 and p%384==0 and (p//384).bit_count()==1, "scale")
    for a,c,b,e in model:
        need(list(map(len,[a,c,b,e]))==[48,1,14,17],"template")
        row=list(a+c*(p-27))
        k=48
        while k<p:
            row[k+5:k+19]=b
            k*=2
        row[p+4:]=e
        yield "".join(row)


def initial():
    n,p=767,384
    l,r,release,_,_,run=state(1,n)
    z,h=0j,1j
    g={}
    def move():
        nonlocal z,h
        v=g.get(z,0)
        g[z]=(v+1)%21
        h*=1j if word[v]=="L" else -1j
        z+=h
        return chr(65+v)
    for _ in range(6092622):
        need(z.imag<n,"earlier record")
        move()
    need((z,h)==(complex(r,n),1j),"record")
    for c in run:
        need(move()==c,"release tape")
    need((z,h)==release,"pose")
    need(all(l-1<=w.real<=r and w.imag<=n for w in g),"visited bounds")
    need(all(w.real>l-1 or w.imag>n-2 for w in g),"fresh wall")
    dep,_=required(1,n,3)
    need(all(g.get(w,0)==ord(c)-65 for w,c in dep.items()),"handoff")
    def at(x,d):
        return chr(65+g.get(complex(x,n-d),0))
    east=base(1,6,30)[1]
    need(all(at(r-j,d)==c for (j,d),c in east.items()),"corner")
    X=l+p+21
    for x in range(X,r-29):
        need("".join(at(x,d) for d in range(7,1,-1))=="IFEEEE","intact")
    need(at(X,8)=="K" and at(X-1,7)!="I","edge")
    for d,line in enumerate(rows(p),2):
        need(line=="".join(at(x,d) for x in range(l,X)),("checkpoint",d))
    print("blank checkpoint",n,6092622+len(run),X)


def launch(p):
    field=list(rows(p))
    writes={}
    z,h=2j,1j
    def old(w):
        x,d=int(w.real),int(w.imag)
        need(-1<=x<p+21 and 2<=d<=13,("domain",x,d))
        return writes.get(w,field[d-2][x] if x>=0 else "A")
    def play(tape):
        nonlocal z,h
        for c in tape:
            need(old(z)==c,("departure",z,c,old(z)))
            writes[z]=chr(ord(c)+1)
            h*=-1j if word[ord(c)-65]=="L" else 1j
            z+=h
    play("CAACDFIIFGEEEHGGFEGGEEEHHIFEIGEEFHKJMNHKNOILOPJFKGEEGGEEEHJKNJLKIKMLJJLKHKMLILNMJGEFGKIGHLJ")
    need((z,h)==(22+9j,1) and all(w.real<22 for w in writes),"launch")
    for x in range(22,p+16):
        pair=old(x+8j)+old(x+9j)
        need(pair in ("FI","EK") if x<p+15 else pair=="FG","two rows")
        play(pair if x%2 else pair[::-1])
    need((z,h)==(p+16+9j,1),"east")
    play("KGGHLHHIMIIJ")
    a=p//2+16
    need((z,h)==(p+14+9j,-1),"west")
    for x in range(p+14,a-1,-1):
        play("GJ" if x%2 else "JG")
    need((z,h)==(a-1+8j,-1),"seam")
    play("FE")
    for x in range(a,p+15):
        play("HE" if x%2 else "EH")
    need((z,h)==(p+15+8j,1),"right end")
    play("JKNJHGEEEHGEEFHJINKKJIFFFJGKKKHLLLIMMMJGEEEHGEEFHNIGIOJLLGKMMHLNNIMOOJGF")
    need((z,h)==(p+21+6j,1),"contact")
    for x,letters in [(p+19,"FE"),(p+20,"LHGEEEE")]:
        d=6 if x==p+19 else 8
        need(all(old(x+(d-i)*1j)==c for i,c in enumerate(letters)),("turn",p,x))


def clocks():
    t=6092622
    p=384
    for entry in csv.reader((HERE/"epochs.csv").read_text().splitlines()[1:]):
        scale,start,end,m,ls,depth,read,total=map(int,entry)
        need((scale,start,end)==(p,2*p-1,4*p-1),"chain")
        elapsed=m+ls
        for j in range(2*p):
            n=start+j
            W=p+21+max(0,j-p)
            X=W-n
            b=X-W%2
            cap=14 if j<p else (30 if W%2 else 6)
            elapsed+=8*n+12-12*(n%2)+2*(n-29-X)+10+4*(n-30-b)+cap+220-24*(n%2)+65
        need(elapsed==total and depth<=p+129 and read<=13,"elapsed time")
        t+=total
        print("record",end,t)
        p*=2


if __name__=="__main__":
    initial()
    for k in range(7):
        launch(384*2**k)
    clocks()
