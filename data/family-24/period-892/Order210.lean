import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder210 176 0xb00c00d00e00f01001101201300000100200000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00000000000000100000100200300000100000100000000100000000000000100000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 22 "" 16384 5594
#last_grid gridOrder210 runOrder210

namespace Order210
def rule := Lift.literal 175 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 76, 77, 78, 79, 81, 82, 84, 86, 90, 92, 93, 94, 95, 110, 122, 134, 146, 158, 163, 166]
def split : Second.Split 10 := ⟨5,7,9,2,1,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xb00c00d00e00f01001101201300000100200000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00e00000000000000100000100200300000100000100000000100000000000000100000000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 76, 77, 78, 79, 81, 82, 84, 86, 90, 92, 93, 94, 95, 110, 122, 134, 146, 158, 163, 166]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=175) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 76, 77, 78, 79, 81, 82, 84, 86, 90, 92, 93, 94, 95, 110, 122, 134, 146, 158, 163, 166]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 5594 (start 22) gridOrder210 := runOrder210

theorem grid : Lift.gate 176 27 22 frame split 44026
    (Carrier.stop 176 schedule gridOrder210) = true := by decide +kernel

theorem entered : Lift.Entry rule 44026 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-20,42,36⟩ 175 22 44026
    (Carrier.stop 176 schedule gridOrder210) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44026 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44026 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 166 [10, 22, 34, 46, 58, 69, 70, 71, 73, 74, 76, 77, 78, 79, 81, 82, 84, 86, 90, 92, 93, 94, 95, 110, 122, 134, 146, 158, 163, 166]

theorem transferred : RawEntry witness split 44026 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44026 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44026 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44026) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44026+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44026) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44026 frame ∧
      Highway (fun i => orbit v (44026+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order210
