import TurmiteLean.Highways.SingleRight.QuickSound

/-! Variable right-turn gaps for arbitrary literal words. Rows now contain
literal colours. The 12-bit digits of t give the wait to the next right.
The inductive chain records only checked evaluations and full-grid joins.
The semantic theorem is proved separately in CarrierSound. -/
namespace TurmiteLean.Highways.SingleRight.KernelMachine.Carrier

open Quick
local notation "L" => Parity.turnLeft

def waits (t : Nat) (v : Four) : Four :=
  ⟨digit t v.a, digit t v.b, digit t v.c, digit t v.d⟩

def added (n : Nat) (v : Four) (i : Nat) : Four :=
  ⟨(v.a+(i+3)/4)%n,(v.b+(i+2)/4)%n,(v.c+(i+1)/4)%n,(v.d+i/4)%n⟩

def result (n t : Nat) (z : Grid) (go : Bool) : Result :=
  let v := view 0 z
  let r := sweep 0 z.h (waits t v)
  ⟨r.heading,added n v (r.moves+go.toNat),r.moves⟩

def next (n t : Nat) (z : Grid) := hop (place 0 z (result n t z true))
def stop (n t : Nat) (z : Grid) := place 0 z (result n t z false)

def propose (n t : Nat) : Nat → Grid → Grid
  | 0, z => z
  | i+1,z => propose n t i (next n t z)

noncomputable def pick (n t a b c d : Nat) (f : Out) (i j k l : Side) : Grid :=
  let x := digit t a
  let y := digit t b
  let z := digit t c
  let u := digit t d
  let emit := fun q r s p v dt h =>
    f (Nat.xor a (Nat.mod (Nat.add a r) n)) (Nat.xor b (Nat.mod (Nat.add b s) n))
      (Nat.xor c (Nat.mod (Nat.add c p) n)) (Nat.xor d (Nat.mod (Nat.add d v) n))
      (Nat.add (Nat.mul 4 q) dt) h
  let A := emit x (Nat.succ x) x x x 1 i
  let B := emit y (Nat.succ y) (Nat.succ y) y y 2 j
  let C := emit z (Nat.succ z) (Nat.succ z) (Nat.succ z) z 3 k
  let D := emit u (Nat.succ u) (Nat.succ u) (Nat.succ u) (Nat.succ u) 4 l
  let cd := Bool.rec D C (Nat.ble z u)
  Bool.rec (Bool.rec cd (Bool.rec cd B (Nat.ble y u)) (Nat.ble y z))
    (Bool.rec cd (Bool.rec cd A (Nat.ble x u)) (Nat.ble x z)) (Nat.ble x y)

noncomputable def tick (n t : Nat) (k : Cont) : Cont := fun x u h lo hi bot topRows time ok =>
  let a := digit hi (Nat.succ x)
  let b := digit hi x
  let c := digit lo x
  let d := digit lo (Nat.succ x)
  let put := fun a b c d dt => Quick.move k x u (changeRow lo x c d) (changeRow hi x b a)
    bot topRows (Nat.add time dt) ok
  Side.rec
    (pick n t a b c d put .north .west .south .east)
    (pick n t d a b c (fun d a b c => put a b c d) .east .north .west .south)
    (pick n t c d a b (fun c d a b => put a b c d) .south .east .north .west)
    (pick n t b c d a (fun b c d a => put a b c d) .west .south .east .north) h

noncomputable def walk (n t : Nat) (y : Int) (r : Nat) : Cont :=
  Nat.rec (motive := fun _ => Cont)
    (fun x u h lo hi bot topRows time ok => ⟨x,y+↑(2*u),h,lo,hi,bot,topRows,time,ok⟩)
    (fun _ k => tick n t k) r

noncomputable def check (n t r : Nat) (z : Grid) := feed (walk n t (z.y-r) r) z 0

inductive Chain (n t : Nat) : Nat → Grid → Grid → Prop where
  | part (r : Nat) (a b : Grid) (eq : check n t r a = b) (ok : b.ok = true) : Chain n t r a b
  | join (i j : Nat) (a b c : Grid) (l : Chain n t i a b) (r : Chain n t j b c) :
      Chain n t (i+j) a c

end TurmiteLean.Highways.SingleRight.KernelMachine.Carrier
