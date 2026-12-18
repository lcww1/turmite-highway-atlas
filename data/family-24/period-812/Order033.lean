import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder033 164 0xa00000100000000000000000100200000000000100000100200000000000000000100000000000000100000000100000100000100000000000100000000100200000000100200300400000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 26 "" 16384 6525
#last_grid gridOrder033 runOrder033

namespace Order033
def rule := Lift.literal 163 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 119, 120, 123, 124, 126, 127, 128, 130, 132, 134, 135, 137, 138, 139, 140, 142, 143, 144, 145, 146, 149, 151, 152, 153, 156, 157, 158, 159, 160, 162]
def split : Second.Split 9 := ⟨0,3,3,6,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,20),.north⟩
def schedule := 0xa00000100000000000000000100200000000000100000100200000000000000000100000000000000100000000100000100000100000000000100000000100200000000100200300400000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 119, 120, 123, 124, 126, 127, 128, 130, 132, 134, 135, 137, 138, 139, 140, 142, 143, 144, 145, 146, 149, 151, 152, 153, 156, 157, 158, 159, 160, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=163) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 119, 120, 123, 124, 126, 127, 128, 130, 132, 134, 135, 137, 138, 139, 140, 142, 143, 144, 145, 146, 149, 151, 152, 153, 156, 157, 158, 159, 160, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 6525 (start 26) gridOrder033 := runOrder033

theorem grid : Lift.gate 164 13 26 frame split 46229
    (Carrier.stop 164 schedule gridOrder033) = true := by decide +kernel

theorem entered : Lift.Entry rule 46229 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-21,33,43⟩ 163 26 46229
    (Carrier.stop 164 schedule gridOrder033) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46229 ≤ 163 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46229 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 119, 120, 123, 124, 126, 127, 128, 130, 132, 134, 135, 137, 138, 139, 140, 142, 143, 144, 145, 146, 149, 151, 152, 153, 156, 157, 158, 159, 160, 162]

theorem transferred : RawEntry witness split 46229 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46229 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46229 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=46229) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46229+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=46229) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 163 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46229 frame ∧
      Highway (fun i => orbit v (46229+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=163) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order033
