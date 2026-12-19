import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder282 171 0xb00c00000100200000000100200000000100200000100000100000000100000100000100200300400000100200000000100200000100200000100200300000000100200000000100000000000000100200300400000100200000000100200300400000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 6722
#last_grid gridOrder282 runOrder282

namespace Order282
def rule := Lift.literal 170 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 124, 125, 128, 129, 133, 136, 139, 140, 143, 148, 150, 152, 153, 155, 157, 160, 161, 164, 165, 168]
def split : Second.Split 10 := ⟨5,1,3,2,7,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-17),.east⟩
def schedule := 0xb00c00000100200000000100200000000100200000100000100000000100000100000100200300400000100200000000100200000100200000100200300000000100200000000100000000000000100200300400000100200000000100200300400000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 124, 125, 128, 129, 133, 136, 139, 140, 143, 148, 150, 152, 153, 155, 157, 160, 161, 164, 165, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=170) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 124, 125, 128, 129, 133, 136, 139, 140, 143, 148, 150, 152, 153, 155, 157, 160, 161, 164, 165, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 6722 (start 16) gridOrder282 := runOrder282

theorem grid : Lift.gate 171 15 16 frame split 56170
    (Carrier.stop 171 schedule gridOrder282) = true := by decide +kernel

theorem entered : Lift.Entry rule 56170 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,41,46⟩ 170 16 56170
    (Carrier.stop 171 schedule gridOrder282) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56170 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56170 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 110, 111, 114, 119, 120, 121, 122, 124, 125, 128, 129, 133, 136, 139, 140, 143, 148, 150, 152, 153, 155, 157, 160, 161, 164, 165, 168]

theorem transferred : RawEntry witness split 56170 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56170 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56170 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=56170) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56170+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=56170) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56170 frame ∧
      Highway (fun i => orbit v (56170+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order282
