import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder338 174 0xb00c00000000000000000000000100000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100200000000000100200000100200300400500000000000100000000100000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 24 "" 16384 7769
#last_grid gridOrder338 runOrder338

namespace Order338
def rule := Lift.literal 173 [10, 22, 34, 46, 58, 71, 74, 76, 78, 79, 81, 82, 83, 89, 92, 93, 94, 97, 99, 110, 122, 134, 146, 158, 160, 161, 163, 165, 166, 167, 168, 169, 170, 171]
def split : Second.Split 10 := ⟨4,5,2,3,3,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,24),.north⟩
def schedule := 0xb00c00000000000000000000000100000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100000100200000000000100200000100200300400500000000000100000000100000100000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[10, 22, 34, 46, 58, 71, 74, 76, 78, 79, 81, 82, 83, 89, 92, 93, 94, 97, 99, 110, 122, 134, 146, 158, 160, 161, 163, 165, 166, 167, 168, 169, 170, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=173) (rs:=[10, 22, 34, 46, 58, 71, 74, 76, 78, 79, 81, 82, 83, 89, 92, 93, 94, 97, 99, 110, 122, 134, 146, 158, 160, 161, 163, 165, 166, 167, 168, 169, 170, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 7769 (start 24) gridOrder338 := runOrder338

theorem grid : Lift.gate 174 14 24 frame split 64897
    (Carrier.stop 174 schedule gridOrder338) = true := by decide +kernel

theorem entered : Lift.Entry rule 64897 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-15,43,42⟩ 173 24 64897
    (Carrier.stop 174 schedule gridOrder338) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64897 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64897 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [10, 22, 34, 46, 58, 71, 74, 76, 78, 79, 81, 82, 83, 89, 92, 93, 94, 97, 99, 110, 122, 134, 146, 158, 160, 161, 163, 165, 166, 167, 168, 169, 170, 171]

theorem transferred : RawEntry witness split 64897 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64897 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64897 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=64897) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64897+i)) 892 (2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=64897) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64897 frame ∧
      Highway (fun i => orbit v (64897+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order338
