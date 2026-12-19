import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder104 149 0xb00c00000000100000000100200300400000100000100200000000000000000000100200300400500600000000000100200000000100000000100000000100000100000100200000100000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 19 "" 16384 7848
#last_grid gridOrder104 runOrder104

namespace Order104
def rule := Lift.literal 148 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 104, 106, 108, 109, 111, 112, 114, 115, 118, 119, 120, 127, 128, 129, 130, 131, 132, 135, 137, 142, 143, 145, 146]
def split : Second.Split 10 := ⟨6,8,5,1,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xb00c00000000100000000100200300400000100000100200000000000000000000100200300400500600000000000100200000000100000000100000000100000100000100200000100000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 149 schedule :=
  Lift.checked (k:=148) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 104, 106, 108, 109, 111, 112, 114, 115, 118, 119, 120, 127, 128, 129, 130, 131, 132, 135, 137, 142, 143, 145, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=148) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 104, 106, 108, 109, 111, 112, 114, 115, 118, 119, 120, 127, 128, 129, 130, 131, 132, 135, 137, 142, 143, 145, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 149 schedule 7848 (start 19) gridOrder104 := runOrder104

theorem grid : Lift.gate 149 15 19 frame split 54576
    (Carrier.stop 149 schedule gridOrder104) = true := by decide +kernel

theorem entered : Lift.Entry rule 54576 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-26,40,44⟩ 148 19 54576
    (Carrier.stop 149 schedule gridOrder104) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54576 ≤ 148 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54576 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 146 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 101, 104, 106, 108, 109, 111, 112, 114, 115, 118, 119, 120, 127, 128, 129, 130, 131, 132, 135, 137, 142, 143, 145, 146]

theorem transferred : RawEntry witness split 54576 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54576 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54576 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=54576) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54576+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=54576) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 148 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54576 frame ∧
      Highway (fun i => orbit v (54576+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=148) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order104
