import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder280 186 0xb00000100000000100200000100000100000100200300000000100200000100200000000000100000100200000000000100000000000000000000100200000100000000000100200300000100000000000000000100200300400000100200300000100000000000000000000000100000100200000100000000000000000100200300000100000100200000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 6553
#last_grid gridOrder280 runOrder280

namespace Order280
def rule := Lift.literal 185 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 96, 98, 102, 103, 104, 105, 106, 108, 111, 113, 114, 115, 116, 117, 118, 119, 121, 125, 130, 131, 132, 133, 134, 136, 140, 141, 142, 144, 147, 148, 149, 150, 151, 152, 154, 155, 156, 159, 161, 162, 163, 166, 169, 170, 174, 176, 178, 181, 182, 184]
def split : Second.Split 10 := ⟨5,1,5,2,7,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,15),.west⟩
def schedule := 0xb00000100000000100200000100000100000100200300000000100200000100200000000000100000100200000000000100000000000000000000100200000100000000000100200300000100000000000000000100200300400000100200300000100000000000000000000000100000100200000100000000000000000100200300000100000100200000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 96, 98, 102, 103, 104, 105, 106, 108, 111, 113, 114, 115, 116, 117, 118, 119, 121, 125, 130, 131, 132, 133, 134, 136, 140, 141, 142, 144, 147, 148, 149, 150, 151, 152, 154, 155, 156, 159, 161, 162, 163, 166, 169, 170, 174, 176, 178, 181, 182, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=185) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 96, 98, 102, 103, 104, 105, 106, 108, 111, 113, 114, 115, 116, 117, 118, 119, 121, 125, 130, 131, 132, 133, 134, 136, 140, 141, 142, 144, 147, 148, 149, 150, 151, 152, 154, 155, 156, 159, 161, 162, 163, 166, 169, 170, 174, 176, 178, 181, 182, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 6553 (start 20) gridOrder280 := runOrder280

theorem grid : Lift.gate 186 15 20 frame split 39826
    (Carrier.stop 186 schedule gridOrder280) = true := by decide +kernel

theorem entered : Lift.Entry rule 39826 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,35,34⟩ 185 20 39826
    (Carrier.stop 186 schedule gridOrder280) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39826 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39826 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 96, 98, 102, 103, 104, 105, 106, 108, 111, 113, 114, 115, 116, 117, 118, 119, 121, 125, 130, 131, 132, 133, 134, 136, 140, 141, 142, 144, 147, 148, 149, 150, 151, 152, 154, 155, 156, 159, 161, 162, 163, 166, 169, 170, 174, 176, 178, 181, 182, 184]

theorem transferred : RawEntry witness split 39826 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39826 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39826 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39826) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39826+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=39826) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39826 frame ∧
      Highway (fun i => orbit v (39826+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order280
