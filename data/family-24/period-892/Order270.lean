import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder270 165 0xb00000100200300400500000000100200000000100000100000100000000100000100000000000000000100200000100000100200300000100200300400500600000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 21 "" 16384 7055
#last_grid gridOrder270 runOrder270

namespace Order270
def rule := Lift.literal 164 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 128, 132, 134, 137, 138, 139, 140, 141, 143, 145, 146, 148, 150, 152, 153, 156, 157, 163]
def split : Second.Split 10 := ⟨5,2,4,2,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xb00000100200300400500000000100200000000100000100000100000000100000100000000000000000100200000100000100200300000100200300400500600000000000000100000100200000000100000100000100000100000100000000000000100000100200300000000100200000100200000000000000100200000000100200300400500000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 128, 132, 134, 137, 138, 139, 140, 141, 143, 145, 146, 148, 150, 152, 153, 156, 157, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=164) (rs:=[10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 128, 132, 134, 137, 138, 139, 140, 141, 143, 145, 146, 148, 150, 152, 153, 156, 157, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 7055 (start 21) gridOrder270 := runOrder270

theorem grid : Lift.gate 165 18 21 frame split 47919
    (Carrier.stop 165 schedule gridOrder270) = true := by decide +kernel

theorem entered : Lift.Entry rule 47919 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,36,41⟩ 164 21 47919
    (Carrier.stop 165 schedule gridOrder270) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47919 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47919 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [10, 22, 34, 46, 58, 69, 70, 71, 73, 79, 80, 83, 84, 85, 86, 89, 92, 93, 97, 99, 100, 101, 102, 104, 106, 108, 110, 112, 113, 116, 118, 119, 120, 121, 128, 132, 134, 137, 138, 139, 140, 141, 143, 145, 146, 148, 150, 152, 153, 156, 157, 163]

theorem transferred : RawEntry witness split 47919 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47919 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47919 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=47919) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47919+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=47919) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47919 frame ∧
      Highway (fun i => orbit v (47919+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order270
