"""Extend the atlas affine checker by one read index, reusing its square lemmas."""
from pathlib import Path
import sys
from collections import Counter

def path(n,r):
    root=('L'*(n-2)+'RL')*6
    w=root[:-3]+r
    p=0j;h=1j;g=Counter();prefix=True
    events=[]
    for i in range(380*n):
        j=g[p]
        if j==len(w):
            assert p==-1-2j and h==(-1 if r=='L' else 1)
            assert i==(372*n-279 if r=='L' else 288*n-235)
            return events
        if j==len(w)-1:prefix=False
        a=w[j]
        if not prefix:events.append(('F'if j==len(w)-1 else a,j))
        g[p]+=1;h*=1j if a=='L'else -1j;p+=h
    raise AssertionError(n)

def batches(n,r):
    v=path(n,r);groups=[]
    while v:
        count=0
        while count<len(v)and v[count][0]=='L':count+=1
        q=count//4
        js=tuple((j+1)//n for _,j in v[:4])if q else ()
        rem=[]
        for c,j in v[q*4:count+1]:
            rem.append('.fresh .'+('left' if r=='L'else 'right') if c=='F' else ('.right 'if c=='R'else'.left ')+str((j+1)//n))
        groups.append((q,js,rem))
        v=v[count+1:]
    return groups
def ops(r):
    out=[]
    for (q,j,a),(u,k,b),(v,l,c) in zip(*(batches(n,r) for n in (7,8,9)),strict=True):
        assert a==b==c and u>=q and v-u==u-q and k==l and (j==k or q==0),(q,u,v,a,b,c,j,k,l)
        if u:out.append('.squares ⟨'+str(q)+','+str(u-q)+'⟩ '+' '.join(map(str,k)))
        out.extend(a)
    return ',\n  '.join(', '.join(out[i:i+5]) for i in range(0,len(out),5))
def checker(src):
    text=(src/'FreeTurn.lean').read_text()
    def clip(a,b):return text[text.index(a):text.index(b,text.index(a))]
    at=clip('structure At','def needed').replace(' < limit m',' < limit m+1')
    old=clip('theorem At.move','local notation').replace(';exact room',';omega')
    fresh=old.replace('At.move','At.fresh').replace('(c : Lift.Compatible m w) (room : g p < limit m)','(room : g p = limit m)').replace('needed m (g p)','Reachability.letter w (limit m)').replace('  have a := c (g p) room\n  rw [turn_rule] at a\n','').replace('s.history,a]','s.history,room]')
    # For the new index only the declared free turn is used.
    part=clip('def Real','end TurmiteLean')
    part=part.replace('  | left (j','  | fresh (r : Rotor)\n  | left (j')
    part=part.replace('def valid (n','def valid (f : Rotor) (n').replace('  | .left j => leftOK','  | .fresh r => decide (r=f ∧ (s.visits s.head).tick.tick.tick = times 6 n)\n  | .left j => leftOK')
    part=part.replace('  | .left _ => move','  | .fresh r => move s r\n  | .left _ => move')
    part=part.replace('  cases op with\n','''  cases op with
  | fresh r =>
    simp only [valid,decide_eq_true_eq] at h
    have x := congrArg (fun z : Line => z.atK k) h.2
    simp only [Compression.Line.tick_eq,mul,len] at x
    unfold Real at a
    have eq : (s.visits s.head).atK k = limit m := by unfold limit;omega
    have u := a.fresh eq (r:=r) (free.symm.trans h.1.symm)
    have xs : (fun x => (if x = s.head then (s.visits s.head).tick else s.visits x).atK k) =
        put (fun p => (s.visits p).atK k) s.head ((s.visits s.head).atK k+1) := by
      funext x; unfold put; split <;> simp [Compression.Line.tick_eq]
    simp only [Real,next,move,Compression.Line.tick_eq,xs]
    exact u
''')
    part=part.replace('valid n s','valid f n s').replace('execute n ','execute f n ').replace('def execute (n','def execute (f : Rotor) (n').replace('def check (n','def check (f : Rotor) (n').replace('check n xs','check f n xs')
    for nam in ['real_next','accepted','conclusion']:
        part=part.replace('theorem '+nam+' ','theorem '+nam+' {f : Rotor} (free : f = Reachability.letter w (limit m)) ')
    part=part.replace('real_next a c','real_next free a c').replace('accepted c len','accepted free c len')
    i=part.index('def check')
    part=part[:i]+part[i:].replace('.tick.tick.tick = times 6 n','.tick.tick = times 6 n').replace(' < limit m)', ' < limit m+1)').replace(' = limit m ∧',' = limit m+1 ∧').replace(' = limit m %',' = (limit m+1) %').replace(' = limit m := by',' = limit m+1 := by')
    return '''import TurmiteLean.Reachability

/-! Extension of FreeTurn.lean to the second freely chosen rank.
The first free letter may be consumed at several cells. -/
open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.NextFree
open FreeTurn (count symbol limit needed room p1 p2 p3 addFour distinct
  Line plus times const val mul leftOK rightOK left_sound right_sound Board init)
variable {n : Line} {k : Nat}

'''+at+old+fresh+'local notation "L" => Parity.turnLeft\n\n'+clip('theorem At.squares','abbrev Line')+part+'end TurmiteLean.Highways.SingleRight.Second.Atlas.NextFree\n'

def emit(src):
    txt=(src/'FirstLetter.lean').read_text()
    out='''import NextFree

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
namespace TurmiteLean.Highways.SingleRight.Second.Atlas.NextFree
open FreeTurn (Line limit)
set_option maxRecDepth 180000
set_option maxHeartbeats 0

'''+txt[txt.index('def run7'):txt.index('theorem proof7')]
    for r,name,t,s,d,h in [('L','left',2325,372,279,'west'),('R','right',1781,288,235,'east')]:
        out+=f"""def after{name} : List Op := [
  {ops(r)}]

theorem check_{name} : check .{name} ⟨7,1⟩ (run7 ++ after{name}) ⟨{t},{s}⟩ (-1,-2) .{h} = true := by
  decide +kernel

theorem second_{name} {{w : Word}} (n : Nat) (hn : 7 ≤ n) (c : Lift.Compatible (n-2) w)
    (turn : Reachability.letter w (limit (n-2)) = .{name}) :
    First w (n-2) ({s}*n-{d}) (-1,-2) .{h} := by
  have len : (⟨7,1⟩ : Line).atK (n-7) = n-2+2 := by simp [Compression.Line.atK];omega
  have clk : (⟨{t},{s}⟩ : Line).atK (n-7) = {s}*n-{d} := by simp [Compression.Line.atK];omega
  rw [← clk]
  exact conclusion turn.symm c len check_{name}

#print axioms second_{name}

"""
    return out+'end TurmiteLean.Highways.SingleRight.Second.Atlas.NextFree\n'
if __name__=='__main__':
    src=Path(sys.argv[1])
    Path('NextFree.lean').write_text(checker(src).replace('count w','FreeTurn.count w').replace('[count,','[FreeTurn.count,').replace('(count symbol','(symbol'))
    Path('SecondRead.lean').write_text(emit(src))
    for n in range(7,65):
        for b in 'LR':path(n,b)
