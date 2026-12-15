"""Negative cases tested before any file digest comparison."""
from verify import *
import copy
if not __debug__:raise RuntimeError('Assertions must be enabled')
def test(kind):
    V,E,_=load(Path(__file__).with_name('graph.json'))
    if kind==0:V[1][0][0]+=1
    if kind==1:E[3][2]-=2
    if kind==2:E[3][3].reverse()
    if kind==3:E[3][3][1][1]=E[3][3][1][2]
    if kind==4:V[4]=copy.deepcopy(V[1])
    if kind==5:E[-1]=copy.deepcopy(E[1])
    if kind==6:E[0][3][1][0]-=2
    if kind==7:
        import verify
        verify.S='LLRLRRLRL'
    try:inspect(V,E)
    except AssertionError:return
    raise AssertionError(kind)
for k in range(8):test(k)
print('Rejected eight changes to ordering, labels, coordinates or identity before digest check.')

