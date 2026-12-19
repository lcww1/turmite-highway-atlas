import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder076 148 0xb00c00d00e00000000000100200000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000100200000100000000000100000100000000100200300000000000000000000100000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 4381
#last_grid gridOrder076 runOrder076

namespace Order076
def rule := Lift.literal 147 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 85, 86, 88, 90, 91, 92, 94, 97, 98, 110, 122, 134, 135, 138, 141, 142, 143]
def split : Second.Split 10 := ⟨0,6,10,7,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xb00c00d00e00000000000100200000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000000100200000100000000000100000100000000100200300000000000000000000100000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 85, 86, 88, 90, 91, 92, 94, 97, 98, 110, 122, 134, 135, 138, 141, 142, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=147) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 85, 86, 88, 90, 91, 92, 94, 97, 98, 110, 122, 134, 135, 138, 141, 142, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 4381 (start 20) gridOrder076 := runOrder076

theorem grid : Lift.gate 148 13 20 frame split 38099
    (Carrier.stop 148 schedule gridOrder076) = true := by decide +kernel

theorem entered : Lift.Entry rule 38099 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-18,37,34⟩ 147 20 38099
    (Carrier.stop 148 schedule gridOrder076) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38099 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38099 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 76, 77, 78, 79, 80, 81, 85, 86, 88, 90, 91, 92, 94, 97, 98, 110, 122, 134, 135, 138, 141, 142, 143]

theorem transferred : RawEntry witness split 38099 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38099 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38099 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=38099) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38099+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=38099) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38099 frame ∧
      Highway (fun i => orbit v (38099+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order076
