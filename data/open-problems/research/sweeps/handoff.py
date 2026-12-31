"""Check the base and handoffs. Coordinates in the normalised frame."""
WORDS = ("LLRLRRLLLRLLLLLLLLLRL", "LLRLRRLLLRLLLLRRLLLRR")
E, S, T = "AADBBBEC", "AACC", "AABDBBCBDDDC"


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def sweep(code):
    return E+"".join(S if c == "S" else T for c in code)+"A"


def state(i,n,k=3):
    l,r = (-n,n) if i == 1 else (86-n,n+20)
    start = (complex(l,n-2), -1j) if i == 1 else (complex(l+1,224-n), 1)
    odd = (i+n)%2
    port = complex(r-1,n-(4*k + (2 if odd else 4)))
    tail = ("DECBAADCEFEDBBFC" if odd else "BECAAADBBBECAACC")+(T+S)*k+"A"
    a = "T"+"TS"*199 if i == 1 else "STTSSSTSSSSTTSTSTSTSTSTSTT"+"TS"*170
    b = "SSSTTTSTSTTSSS"+"ST"*136+"S"
    for _ in range(n-400):
        a,b = [s.translate(str.maketrans("ST","TS"))+"S" for s in (a,b)]
    run = sweep(a)+(sweep(b) if i == 2 else "")+E[:7]
    return l,r,start,port,tail,run


def path(i,z,d,tape):
    sites = {}
    for c in tape:
        h = sites.setdefault(z,"")
        need(not h or ord(h[-1])+1 == ord(c), (z,h,c))
        sites[z] += c
        d *= 1j if WORDS[i-1][ord(c)-65] == "L" else -1j
        z += d
    return sites,(z,d)


def required(i,n,k):
    l,r,_,port,tail,_ = state(i,n,k)
    end = state(i,n+1)
    lead,pose = path(i,port,1,tail)
    need(len(tail) == 17+16*k and pose == (complex(r+1,n+1),1j), pose)
    need(all(r-1 <= z.real <= r+1 and z.imag <= n for z in lead), "east band")
    sites,release = path(i,port,1,tail+end[-1])
    need(release == end[2], release)
    need(all(l-2 <= z.real <= r+1 and z.imag <= n+1 for z in sites), "extent")
    dep = {z:h[0] for z,h in sites.items()}
    if (n+i)%2:
        for z,c in [(complex(r,n-(4*k+3)),"B"),(complex(r+1,n-(4*k+3)),"A")]:
            need(z not in sites,"carry overwritten")
            dep[z] = c
    for z,c in dep.items():
        need(not ((l-1 if i == 1 else l+1) <= z.real <= r-2 and -n <= z.imag <= n-2),
             ("dependency in rectangle",i,n,z))
        if z.real < l-1 or z.real > r or z.imag > n:
            need(c == "A", ("exterior",z))
    return dep,sites


def update(i,n,k,q):
    dep,sites = required(i,n,k)
    future,_ = required(i,n+1,q)
    l,r = state(i,n)[:2]
    for z,c in future.items():
        if z in sites:
            need(chr(ord(sites[z][-1])+1) == c, ("write",z,c))
        elif z in dep:
            need(dep[z] == c, ("carry",z,c))
        else:
            need((z.real < l-1 or z.real > r or z.imag > n) and c == "A", ("missing",z,c))


def base(i):
    l,r,release,_,_,run = state(i,400)
    z,d = 0j, (1j if i == 1 else -1j)
    grid = {}
    def step():
        nonlocal z,d
        a = grid.get(z,0)
        grid[z] = (a+1)%21
        d *= 1j if WORDS[i-1][a] == "L" else -1j
        z += d
        return chr(65+a)
    clock = 0
    while z.imag < 400:
        step()
        clock += 1
        need(clock <= 3_000_000, "base clock")
    need((z,d) == (complex(r,400),1j), "record")
    for c in run:
        need(step() == c, "initial crossing")
    need((z,d) == release and all(l-1 <= p.real <= r and p.imag <= 400 for p in grid), "base")
    for q in (range(1,4) if (400+i)%2 else [3]):
        dep,_ = required(i,400,q)
        need(all(grid.get(p,0) == ord(c)-65 for p,c in dep.items()), "initial dependencies")
    print(i, "base release", clock+len(run), "checked")


if __name__ == "__main__":
    for i in (1,2):
        base(i)
        for n in range(400,406):
            for k in range(1,4):
                for q in ([k] if (i+n)%2 else range(1,k+1)):
                    update(i,n,k,q)
        print(i, "both parities and two further insertions checked")
