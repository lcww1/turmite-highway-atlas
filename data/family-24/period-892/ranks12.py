from pathlib import Path
import itertools,sys
from collections import Counter
def paths(n,r,limit=2000):
 K=6*n-3
 w=(('L'*(n-2)+'RL')*6)[:-3]+r
 p=0j;h=1j;g=Counter();events=[]
 for i in range(limit*n):
    j=g[p]
    if j==len(w):
        return (i,p,h),events
    a=w[j]
    events.append((a,j))
    g[p]+=1;h*=1j if a=='L'else -1j;p+=h
 return (0,None,None),events
def bits(u):return map(''.join,itertools.product('LR',repeat=u))
if __name__=='__main__':
 for k in range(2,6):
    for r in bits(k):
        a=[paths(n,r)[0] for n in range(7,23)]
        s=a[-1][0]-a[-2][0];d=s*22-a[-1][0]
        base=max([6]+[i+7 for i,(t,p,h) in enumerate(a)if t!=s*(i+7)-d or (p,h)!=a[-1][1:]])+1
        print(r,base,s,d,*a[-1][1:], [q[0]for q in a[:base-7]])
