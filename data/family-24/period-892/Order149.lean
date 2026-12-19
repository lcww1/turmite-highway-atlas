import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder149 157 0xb00000100000100000000000000000000100200000000100000000100000100000100000000000100200300000100000100200300400500600700000100200000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 25 "" 16384 4783
#last_grid gridOrder149 runOrder149

namespace Order149
def rule := Lift.literal 156 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 117, 125, 127, 131, 132, 133, 135, 137, 139, 140, 142, 143, 146, 147, 148, 149, 150, 151, 153, 155]
def split : Second.Split 10 := ⟨6,4,4,1,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000100000100000000000000000000100200000000100000000100000100000100000000000100200300000100000100200300400500600700000100200000000100200000100200300400000100000000100000100200000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 117, 125, 127, 131, 132, 133, 135, 137, 139, 140, 142, 143, 146, 147, 148, 149, 150, 151, 153, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=156) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 117, 125, 127, 131, 132, 133, 135, 137, 139, 140, 142, 143, 146, 147, 148, 149, 150, 151, 153, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 4783 (start 25) gridOrder149 := runOrder149

theorem grid : Lift.gate 157 13 25 frame split 36983
    (Carrier.stop 157 schedule gridOrder149) = true := by decide +kernel

theorem entered : Lift.Entry rule 36983 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-16,38,32⟩ 156 25 36983
    (Carrier.stop 157 schedule gridOrder149) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36983 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36983 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 100, 102, 103, 105, 110, 113, 114, 117, 125, 127, 131, 132, 133, 135, 137, 139, 140, 142, 143, 146, 147, 148, 149, 150, 151, 153, 155]

theorem transferred : RawEntry witness split 36983 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36983 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36983 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36983) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36983+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=36983) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36983 frame ∧
      Highway (fun i => orbit v (36983+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order149
