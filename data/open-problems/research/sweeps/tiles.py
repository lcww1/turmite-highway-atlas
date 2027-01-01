"""Local criterion. Check only the turn history at each used site."""
from switch import BEFORE, WORDS, need


def tile(marker):
    w = 12 if marker else 2
    # (entry side, exit side, moves). Left arrivals go east at d=8.
    # Right arrivals go west at d=9.
    history = {}
    entries = [("L","L",18),("L","R",124),("R","R",22)] if marker else [
        ("L","R",4),("R","L",4),("L","R",4)]
    for src,dst,n in entries:
        x,d,h = (0,8,1) if src=="L" else (w-1,9,3)
        for _ in range(n):
            need(0<=x<w and 2<=d<=20, (x,d,h))
            old = BEFORE[d-2][2][22+x] if marker else BEFORE[d-2][1]
            site = x,d
            seq = history.get(site,"")
            turn = WORDS[0][(ord(old)-65+len(seq))%21]
            history[site] = seq+turn
            h = (h+(1 if turn=="R" else -1))%4
            x,d = x+(0,1,0,-1)[h],d+(-1,0,1,0)[h]
        need((x,d,h)==((w,8,1) if dst=="R" else (-1,9,3)), "exit")
    need(len(history)==(79 if marker else 6),"site count")
    print("width",w,"sites",len(history),"moves",sum(n for _,_,n in entries))
    for d in range(7,19):
        row = [history.get((x,d),".") for x in range(w)]
        if any(c!="." for c in row):
            print(d,*row)
    need(all(7<=d<=18 for x,d in history),"mask depth")


if __name__=="__main__":
    tile(False)
    tile(True)
