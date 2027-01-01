"""Two explicit suppliers to a blank half-plane. Verify translated rays independently."""
from handoff import WORDS, need


def run(rule, heights, lag):
    field={}
    def move():
        nonlocal z,heading
        c=field.get(z,0)
        field[z]=(c+1)%len(rule)
        heading*=1j if rule[c]=="L" else -1j
        z+=heading

    for i,y in enumerate(heights,1):
        need(y%2==0,"entry parity")
        z,heading=y*1j,1
        t=0
        while 0<=z.real<24:
            move()
            t+=1
            need(t<=3000,"prefix guard")
        need(z.real==(24 if i==len(heights) else -1),"first far landing")
    need(heading==1,"east")
    start=z
    prior=field.copy()
    cells=set()
    for _ in range(lag):
        cells.add(z)
        move()
    v=2+2j
    need((z,heading)==(start+v,1) and min(w.real for w in cells)>0,"translation")
    upper=max(w.real for w in field)
    for c in cells:
        while c.real<=upper:
            need(prior.get(c,0)==field.get(c+v,0),"future ray")
            c+=v
    print(rule,len(heights),t,start,lag,v)


if __name__=="__main__":
    for word in WORDS:
        run(word,[-2,-2,-2,-4,-2,-4,-4,2,-6,-4,0,2,0],168)
        run(word,[-2,-2,-2,-4,-2,-4,-4,-6,-4,-2,4,0,4,0],196)
