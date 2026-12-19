import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder190 132 0xb00c00000000000100200000000100200300400000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 5503
#last_grid gridOrder190 runOrder190

namespace Order190
def rule := Lift.literal 131 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 129]
def split : Second.Split 10 := ⟨6,0,7,1,8,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,-10),.east⟩
def schedule := 0xb00c00000000000100200000000100200300400000000000100000000100000000100200300400000100200000100200300400000100000000000100000000000100200300000000000000000000100000100000000000100200000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 132 schedule :=
  Lift.checked (k:=131) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 129]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=131) (rs:=[10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 129]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 132 schedule 5503 (start 21) gridOrder190 := runOrder190

theorem grid : Lift.gate 132 18 21 frame split 47680
    (Carrier.stop 132 schedule gridOrder190) = true := by decide +kernel

theorem entered : Lift.Entry rule 47680 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,41,41⟩ 131 21 47680
    (Carrier.stop 132 schedule gridOrder190) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47680 ≤ 131 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47680 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 129 [10, 22, 34, 46, 58, 69, 71, 74, 75, 76, 78, 80, 81, 82, 83, 84, 85, 89, 90, 91, 93, 94, 95, 97, 102, 105, 110, 111, 113, 114, 116, 117, 118, 123, 124, 127, 128, 129]

theorem transferred : RawEntry witness split 47680 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47680 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47680 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=47680) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47680+i)) 892 (2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=47680) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 131 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47680 frame ∧
      Highway (fun i => orbit v (47680+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=131) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order190
