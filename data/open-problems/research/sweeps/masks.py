"""Compute exactly which initial colours the switch proof consults."""
from switch import prove, boundaries, BEFORE, need


def part(used,x,y):
    return {(c-x,z) for c,z in used if x<=c<y}


def render(name,sites,width,idx):
    print(name,len(sites))
    for z,row in enumerate(BEFORE):
        print(z+2, "".join(row[idx][0 if idx==1 else x] if (x,z) in sites else "."
                           for x in range(width)))


m,s = prove(384,"M"),prove(384,"S")
need(part(m,5,352)==part(s,5,352),"common mask")
cuts = list(boundaries(384))
for a,b in zip(cuts,cuts[1:]):
    sample = 72 if b-a==2 else 80
    need(part(m,a,b)==part(m,sample,sample+b-a),"duplicate")
for name,sites,x,y,j,n in [("left",m,5,72,0,622),("background",m,72,74,1,16),
                           ("patch",m,80,120,2,371),("M",m,352,410,3,613),
                           ("S",s,352,405,4,493)]:
    cells = part(sites,x,y)
    need(len(cells)==n,name)
    render(name,cells,y-x,j)
