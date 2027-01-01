"""Independent finite checks for the eastern strip. Run next to handoff.py."""
from handoff import WORDS, need, state

MAX_DEPTH = 16


def base(i, h, width):
    """Read the two corner templates in coordinates (R−x,n−y)."""
    z, u = 0j, (1j if i == 1 else -1j)
    grid = {}
    clock = 0
    def step():
        nonlocal z,u,clock
        a = grid.get(z,0)
        grid[z] = (a+1)%21
        u *= 1j if WORDS[i-1][a] == "L" else -1j
        z += u
        clock += 1
        need(clock <= 3_000_000, "base clock")
        return chr(65+a)

    templates = []
    for n in (400,401):
        _, r, release, _, _, run = state(i,n)
        while z.imag < n:
            step()
        need((z,u) == (complex(r,n),1j), "north record")
        for c in run:
            need(step()==c,"sweep tape")
        need((z,u)==release, "release")
        def colour(j,d):
            return chr(65+grid.get(complex(r-j,n-d),0))
        need([colour(j,2) for j in range(n+1)] == list("BDF"+"E"*(n-2)), "depth 2")
        for j in range(width,n+1):
            need("".join(colour(j,d) for d in range(3,h+2)) == "E"*(h-3)+"FI", "strip")
        templates.append({(j,d):colour(j,d) for j in range(width) for d in range(2,MAX_DEPTH+1)})
        print("word",i,"row",n,"template from blank at",clock)
    return templates


def move(i, table, z, u):
    """Internal geometry has real coordinate j and imaginary part d. East is −1."""
    p = z.real,z.imag
    a = ord(table[p])-65
    table[p] = chr(65+(a+1)%21)
    u *= 1j if WORDS[i-1][a] == "L" else -1j
    return z+u,u


def column(i, h, q):
    """A column of parity q, with its two eastward passages and one westward."""
    table = {(q,d):c for d,c in enumerate("EFI",h-1)}
    for direction,depth,other in ((-1,h+1-q,h+q), (1,h+1-q,h+q), (-1,h-1+q,h-q)):
        z, u = complex(q,depth),direction
        for _ in range(2):
            z,u = move(i,table,z,u)
        need((z,u)==(complex(q+direction,other),direction),"column output")
    need("".join(table[q,d] for d in range(h-1,h+2))=="FIK","column result")


def corner(i, h, width, p, old, new):
    need(width%2==0,'corner parity')
    table = old.copy()
    _,_,_,port,climb,_ = state(i,400+p)
    depth = 400+p-int(port.imag)
    durations = []
    for target in ((complex(width,h+1),1),(complex(1,depth),-1)):
        z,u = complex(width-1,h),-1
        t = 0
        while 2 <= z.real < width:
            z,u = move(i,table,z,u)
            t += 1
            need(t < 1000,"corner guard")
        need((z,u)==target,"corner output")
        durations.append(t)
    for d in range(2,MAX_DEPTH+1):
        table[-1,d] = "A"
    for c in climb:
        if z.imag>=2:
            need(table[z.real,z.imag]==c,"climb input")
            z,u = move(i,table,z,u)
        else:
            # The regular sweep handoff already supplies depths 0 and 1.
            u *= 1j if WORDS[i-1][ord(c)-65] == "L" else -1j
            z += u
    need((z,u)==(-1-1j,-1j),"climb end")
    for (j,d),c in new.items():
        if d >= 3:
            need(table[j-1,d-1]==c,("corner supply",j,d))
    need("".join(table[width-1,d] for d in range(2,h+1))=="E"*(h-3)+"FI", "strip supply")
    need(durations == [10,220-(24 if i==1 else 56)*p], "corner clocks")
    print("word",i,"parity",p,"corner moves",*durations,"depth",depth,"handoff passed")


if __name__ == "__main__":
    for i,h,width in ((1,6,30),(2,4,18)):
        templates = base(i,h,width)
        for p in (0,1):
            column(i,h,p)
            corner(i,h,width,p,templates[p],templates[1-p])
