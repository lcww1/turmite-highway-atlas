import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder292 142 0xb00c00d00e00000000000100200300400000000100000100200300400500000000100000100200300000100200300400500600700000000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 3747
#last_grid gridOrder292 runOrder292

namespace Order292
def rule := Lift.literal 141 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 114, 118, 120, 121, 127, 129, 130, 135, 136, 137]
def split : Second.Split 10 := ⟨5,0,4,2,8,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00c00d00e00000000000100200300400000000100000100200300400500000000100000100200300000100200300400500600700000000000000100200300400000000100000100000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 142 schedule :=
  Lift.checked (k:=141) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 114, 118, 120, 121, 127, 129, 130, 135, 136, 137]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=141) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 114, 118, 120, 121, 127, 129, 130, 135, 136, 137]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 142 schedule 3747 (start 21) gridOrder292 := runOrder292

theorem grid : Lift.gate 142 13 21 frame split 27707
    (Carrier.stop 142 schedule gridOrder292) = true := by decide +kernel

theorem entered : Lift.Entry rule 27707 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,32,30⟩ 141 21 27707
    (Carrier.stop 142 schedule gridOrder292) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27707 ≤ 141 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27707 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 137 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 95, 97, 98, 103, 104, 105, 106, 114, 118, 120, 121, 127, 129, 130, 135, 136, 137]

theorem transferred : RawEntry witness split 27707 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27707 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27707 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=27707) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27707+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=27707) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 141 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27707 frame ∧
      Highway (fun i => orbit v (27707+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=141) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order292
