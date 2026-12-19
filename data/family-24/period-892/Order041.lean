import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder041 153 0xb00c00d00e00f01000000000100000000100200300400500000000100200000000000100200000000000000000100200300400500600700800000000000000100000000000100000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 4888
#last_grid gridOrder041 runOrder041

namespace Order041
def rule := Lift.literal 152 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 108, 109, 111, 112, 113, 114, 123, 124, 125, 126, 127, 130, 131, 132, 135, 136, 142, 143, 145, 146]
def split : Second.Split 10 := ⟨0,3,8,7,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xb00c00d00e00f01000000000100000000100200300400500000000100200000000000100200000000000000000100200300400500600700800000000000000100000000000100000100200300400500600000000000100000000000000000000100000000000000000000000100200300000000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 153 schedule :=
  Lift.checked (k:=152) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 108, 109, 111, 112, 113, 114, 123, 124, 125, 126, 127, 130, 131, 132, 135, 136, 142, 143, 145, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=152) (rs:=[10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 108, 109, 111, 112, 113, 114, 123, 124, 125, 126, 127, 130, 131, 132, 135, 136, 142, 143, 145, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 153 schedule 4888 (start 20) gridOrder041 := runOrder041

theorem grid : Lift.gate 153 13 20 frame split 37609
    (Carrier.stop 153 schedule gridOrder041) = true := by decide +kernel

theorem entered : Lift.Entry rule 37609 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-13,38,31⟩ 152 20 37609
    (Carrier.stop 153 schedule gridOrder041) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37609 ≤ 152 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37609 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 146 [10, 22, 34, 46, 58, 69, 71, 76, 77, 81, 82, 83, 84, 85, 86, 87, 89, 90, 91, 92, 93, 94, 96, 97, 98, 105, 107, 108, 109, 111, 112, 113, 114, 123, 124, 125, 126, 127, 130, 131, 132, 135, 136, 142, 143, 145, 146]

theorem transferred : RawEntry witness split 37609 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37609 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37609 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=37609) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37609+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=37609) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 152 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37609 frame ∧
      Highway (fun i => orbit v (37609+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=152) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order041
