"""Check that every raw entrance passes the reversible search's local filter."""
def check(target,targets):
    for d in targets.splits(17):
        g=target.history(17,d)
        X,Y,Z=g[-4,-3],g[-2,-5],g[3,-3]
        assert (g[0,0],g[-3,-4],g[-4,-1],g[-5,1])==(15,84,33,14)
        assert 50<=X<=62 and 50<=Y<=63 and 0<=Z<=15
        assert g[1,1]==0 and g[-1,0]==31 and g[-1,1]==15
        assert g[-3,-3]==X+4 and g[2,-3]==Z+16
