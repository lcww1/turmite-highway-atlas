import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder310 166 0xb00c00d00000000000100000100000000100000000100000000000000000000100200000000000100200300000100200000000100200300400500600700800900000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 6110
#last_grid gridOrder310 runOrder310

namespace Order310
def rule := Lift.literal 165 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 132, 133, 136, 140, 141, 142, 145, 146, 147, 148, 149, 150, 152, 153, 155, 156, 158, 160, 161, 162]
def split : Second.Split 10 := ⟨4,7,8,3,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-16),.south⟩
def schedule := 0xb00c00d00000000000100000100000000100000000100000000000000000000100200000000000100200300000100200000000100200300400500600700800900000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100000000000000000000100200300400000100000000100000000000100000000000000000000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 132, 133, 136, 140, 141, 142, 145, 146, 147, 148, 149, 150, 152, 153, 155, 156, 158, 160, 161, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=165) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 132, 133, 136, 140, 141, 142, 145, 146, 147, 148, 149, 150, 152, 153, 155, 156, 158, 160, 161, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 6110 (start 14) gridOrder310 := runOrder310

theorem grid : Lift.gate 166 13 14 frame split 40985
    (Carrier.stop 166 schedule gridOrder310) = true := by decide +kernel

theorem entered : Lift.Entry rule 40985 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-17,27,41⟩ 165 14 40985
    (Carrier.stop 166 schedule gridOrder310) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40985 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40985 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [10, 22, 34, 46, 58, 69, 70, 71, 72, 73, 74, 75, 76, 78, 79, 80, 82, 83, 85, 90, 91, 92, 93, 94, 95, 97, 99, 110, 122, 132, 133, 136, 140, 141, 142, 145, 146, 147, 148, 149, 150, 152, 153, 155, 156, 158, 160, 161, 162]

theorem transferred : RawEntry witness split 40985 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40985 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40985 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40985) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40985+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=40985) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40985 frame ∧
      Highway (fun i => orbit v (40985+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order310
