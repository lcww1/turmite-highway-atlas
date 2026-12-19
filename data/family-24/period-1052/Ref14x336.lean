import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x336 171 0xd00000000100200300400500600700800000000000000100200300000000000100000000000000000100000100000000100000100000100000000000100200000100200300400500600000000100200300400500000100000100000000000000100200000100200000000100000000100200300000100000100200300400500600000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2323
#last_grid gridRef14x336 runRef14x336

namespace Ref14x336
def rule := Lift.literal 170 [12, 26, 40, 54, 68, 81, 82, 84, 91, 93, 97, 98, 100, 101, 104, 107, 108, 109, 110, 112, 114, 120, 121, 128, 131, 132, 133, 135, 137, 139, 140, 142, 144, 145, 146, 147, 148, 150, 151, 152, 156, 157, 158, 159, 168, 169]
def split : Second.Split 12 := ⟨2,3,11,7,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xd00000000100200300400500600700800000000000000100200300000000000100000000000000000100000100000000100000100000100000000000100200000100200300400500600000000100200300400500000100000100000000000000100200000100200000000100000000100200300000100000100200300400500600000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 91, 93, 97, 98, 100, 101, 104, 107, 108, 109, 110, 112, 114, 120, 121, 128, 131, 132, 133, 135, 137, 139, 140, 142, 144, 145, 146, 147, 148, 150, 151, 152, 156, 157, 158, 159, 168, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=170) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 91, 93, 97, 98, 100, 101, 104, 107, 108, 109, 110, 112, 114, 120, 121, 128, 131, 132, 133, 135, 137, 139, 140, 142, 144, 145, 146, 147, 148, 150, 151, 152, 156, 157, 158, 159, 168, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 2323 (start 11) gridRef14x336 := runRef14x336

theorem grid : Lift.gate 171 21 11 frame split 28524
    (Carrier.stop 171 schedule gridRef14x336) = true := by decide +kernel

theorem entered : Lift.Entry rule 28524 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,27,34⟩ 170 11 28524
    (Carrier.stop 171 schedule gridRef14x336) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28524 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28524 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [12, 26, 40, 54, 68, 81, 82, 84, 91, 93, 97, 98, 100, 101, 104, 107, 108, 109, 110, 112, 114, 120, 121, 128, 131, 132, 133, 135, 137, 139, 140, 142, 144, 145, 146, 147, 148, 150, 151, 152, 156, 157, 158, 159, 168, 169]

theorem transferred : RawEntry witness split 28524 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28524 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28524 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=28524) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28524+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=28524) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28524 frame ∧
      Highway (fun i => orbit v (28524+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x336
