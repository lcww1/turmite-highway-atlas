import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder082 184 0xb00000100200300400500000100000000100200000000100000000000100000100200300400500600000100000100000000000000000000000000100200000000100000100000000000100000100200000100000100200300400000000100000000100000100200300400500600000100200000000100200300000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 6980
#last_grid gridOrder082 runOrder082

namespace Order082
def rule := Lift.literal 183 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 106, 107, 110, 117, 119, 120, 122, 123, 128, 130, 133, 135, 136, 137, 139, 141, 142, 145, 146, 147, 148, 149, 150, 151, 152, 154, 156, 163, 165, 166, 167, 169, 170, 173, 174, 176, 182]
def split : Second.Split 10 := ⟨0,7,5,7,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xb00000100200300400500000100000000100200000000100000000000100000100200300400500600000100000100000000000000000000000000100200000000100000100000000000100000100200000100000100200300400000000100000000100000100200300400500600000100200000000100200300000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 106, 107, 110, 117, 119, 120, 122, 123, 128, 130, 133, 135, 136, 137, 139, 141, 142, 145, 146, 147, 148, 149, 150, 151, 152, 154, 156, 163, 165, 166, 167, 169, 170, 173, 174, 176, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=183) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 106, 107, 110, 117, 119, 120, 122, 123, 128, 130, 133, 135, 136, 137, 139, 141, 142, 145, 146, 147, 148, 149, 150, 151, 152, 154, 156, 163, 165, 166, 167, 169, 170, 173, 174, 176, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 6980 (start 19) gridOrder082 := runOrder082

theorem grid : Lift.gate 184 18 19 frame split 44352
    (Carrier.stop 184 schedule gridOrder082) = true := by decide +kernel

theorem entered : Lift.Entry rule 44352 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-16,31,37⟩ 183 19 44352
    (Carrier.stop 184 schedule gridOrder082) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44352 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44352 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 106, 107, 110, 117, 119, 120, 122, 123, 128, 130, 133, 135, 136, 137, 139, 141, 142, 145, 146, 147, 148, 149, 150, 151, 152, 154, 156, 163, 165, 166, 167, 169, 170, 173, 174, 176, 182]

theorem transferred : RawEntry witness split 44352 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44352 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44352 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44352) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44352+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=44352) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44352 frame ∧
      Highway (fun i => orbit v (44352+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order082
