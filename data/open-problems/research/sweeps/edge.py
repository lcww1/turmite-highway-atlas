"""Local word-1 check at the moving edge. See edge.md and east.py."""
from handoff import WORDS, need, state


def base():
    _,_,release,_,_,run = state(1,400)
    z,u = 0j,1j
    grid = {}
    def step():
        nonlocal z,u
        a = grid.get(z,0)
        grid[z]=(a+1)%21
        u *= 1j if WORDS[0][a]=="L" else -1j
        z += u
        return chr(65+a)
    for _ in range(1_694_384-len(run)):
        need(z.imag<400, "initial record")
        step()
    need((z,u)==(400+400j,1j),"record pose")
    for c in run:
        need(step()==c, "base reads")
    need((z,u)==release,"base release")
    def intact(x):
        return "".join(chr(grid.get(complex(x,y),0)+65) for y in range(393,399))=="IFEEEE"
    need(all(intact(x) for x in range(-187,371)) and not intact(-188),"initial edge")
    need(grid[-187+392j]==10,"initial K")
    print("initial X = -187, q = 1, K below edge")


def check(kind,v):
    q = int(kind != "S")
    # Real part x-b, imaginary part y-H. Stars are unspecified.
    masks = {
        "S":  {-1:"**FE",0:"*IFE"},
        "M":  {-1:"**FE",0:v+"HGE",1:"KIFE"},
        "L":  {-3:"**FE",-2:"*JGE",-1:"*HG*",0:v+"HG*",1:"KIFE"},
    }
    grid = {complex(k,a):c for k,row in masks[kind].items()
            for a,c in enumerate(row,-2) if c != "*"}

    def walk(z,u,tape):
        for c in tape:
            need(grid[z]==c, (kind,z,c,grid[z]))
            grid[z] = chr(ord(c)+1)
            u *= 1j if WORDS[0][ord(c)-65]=="L" else -1j
            z += u
        return z,u

    need(walk(q+(q-1)*1j,1,"FI" if q else "IF") == (q+1-q*1j,1), "outbound")
    if q:
        need(walk(1,-1,"GJ") == (-1j,-1), "inbound")
    turns = {"S":"JGFEEH","M":"HKKKILLLJGFEEH","L":"HKKKILLLJGGHKHHILIIJJGFEEHJKMJ"}
    tape = turns[kind]
    if v=="L":
        tape = tape.replace("HKKKILLL","HLKKIMLL")
    need(walk(-1j,-1,tape) == (1,1), "turn")
    if q:
        need(walk(1,1,"HE") == (2+1j,1), "finish X")
    a = int(kind=="L")
    for k in range(a,q+1):
        need(grid[k]=="I" and grid[k+1j]=="F", "next strip")
    need(grid[a-1]==("K" if a else "G"), "obstruction")
    if not a:
        need(grid[a-1j]=="K","K below next edge")
    print(kind,tape,"q",q,"next q",(1-a)%2,"shift",a-q)


if __name__=="__main__":
    base()
    check("S","K")
    for kind in ("M","L"):
        for v in "KL":
            check(kind,v)
