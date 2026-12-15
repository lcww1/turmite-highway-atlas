"""Export one already verified example using the prescribed bottom cut."""
from audit_family import *
from contextlib import redirect_stdout
import argparse
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('k',type=int)
    parser.add_argument('prefix',type=int,choices=(109,157))
    parser.add_argument('middle',type=int,choices=(40,72,104))
    parser.add_argument('rank',type=int)
    args=parser.parse_args()
    if args.k<0 or not 0<=args.rank<multiplicity(args.k,args.middle):
        parser.error('Use a nonnegative k and a zero-based rank below the series count')
    with redirect_stdout(sys.stderr):choices,coeff=certify(None)
    plan,P,minimum=decode(args.rank,int(args.prefix==157),args.middle,args.k,choices,coeff)
    cycle,cells=play(plan,P,minimum)
    print(json.dumps(dict(k=args.k,prefix=args.prefix,middle=args.middle,rank=args.rank,
        period=P,drift=[-2,2],start=[0,0,2],word='LLRLRRL',turns=cycle,
        fixed_cut_minimum=minimum,cells=[[x,y,c]for (x,y),c in sorted(cells.items())]),
        separators=(',',':')))

