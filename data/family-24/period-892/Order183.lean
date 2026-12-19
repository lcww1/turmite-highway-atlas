import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder183 137 0xb00c00000000000000000000100200300400000000100000000000100000100200000100200300000000100000100000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 16 "" 16384 6458
#last_grid gridOrder183 runOrder183

namespace Order183
def rule := Lift.literal 136 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 107, 109, 110, 114, 117, 119, 120, 121, 123, 124, 129, 130, 131, 132, 133, 134]
def split : Second.Split 10 := ⟨6,1,3,1,7,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-13),.east⟩
def schedule := 0xb00c00000000000000000000100200300400000000100000000000100000100200000100200300000000100000100000100200300400500600700000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 137 schedule :=
  Lift.checked (k:=136) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 107, 109, 110, 114, 117, 119, 120, 121, 123, 124, 129, 130, 131, 132, 133, 134]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=136) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 107, 109, 110, 114, 117, 119, 120, 121, 123, 124, 129, 130, 131, 132, 133, 134]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 137 schedule 6458 (start 16) gridOrder183 := runOrder183

theorem grid : Lift.gate 137 15 16 frame split 53706
    (Carrier.stop 137 schedule gridOrder183) = true := by decide +kernel

theorem entered : Lift.Entry rule 53706 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-16,42,40⟩ 136 16 53706
    (Carrier.stop 137 schedule gridOrder183) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53706 ≤ 136 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53706 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 134 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 105, 107, 109, 110, 114, 117, 119, 120, 121, 123, 124, 129, 130, 131, 132, 133, 134]

theorem transferred : RawEntry witness split 53706 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53706 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53706 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=53706) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53706+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=53706) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 136 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53706 frame ∧
      Highway (fun i => orbit v (53706+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=136) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order183
