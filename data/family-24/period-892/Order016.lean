import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder016 175 0xb00c00d00e00000100000100000000000100000100200000100200300000100200000100200300400000100200000100200000000000000000000000000000100200000100000000000100000000000100200000000100200000100000000000100000000000100200300400000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 20 "" 16384 12041
#last_grid gridOrder016 runOrder016

namespace Order016
def rule := Lift.literal 174 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 107, 108, 109, 111, 112, 113, 115, 118, 119, 122, 123, 124, 126, 127, 128, 130, 133, 134, 135, 136, 137, 138, 139, 140, 141, 144, 147, 152, 155, 159, 162, 164, 165, 166, 168, 170]
def split : Second.Split 10 := ⟨7,7,5,0,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,15),.west⟩
def schedule := 0xb00c00d00e00000100000100000000000100000100200000100200300000100200000100200300400000100200000100200000000000000000000000000000100200000100000000000100000000000100200000000100200000100000000000100000000000100200300400000100200000100200300400500000100200000000100200000100000000000000000000000000100000100000100200000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 107, 108, 109, 111, 112, 113, 115, 118, 119, 122, 123, 124, 126, 127, 128, 130, 133, 134, 135, 136, 137, 138, 139, 140, 141, 144, 147, 152, 155, 159, 162, 164, 165, 166, 168, 170]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=174) (rs:=[10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 107, 108, 109, 111, 112, 113, 115, 118, 119, 122, 123, 124, 126, 127, 128, 130, 133, 134, 135, 136, 137, 138, 139, 140, 141, 144, 147, 152, 155, 159, 162, 164, 165, 166, 168, 170]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 12041 (start 20) gridOrder016 := runOrder016

theorem grid : Lift.gate 175 31 20 frame split 76794
    (Carrier.stop 175 schedule gridOrder016) = true := by decide +kernel

theorem entered : Lift.Entry rule 76794 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-19,46,54⟩ 174 20 76794
    (Carrier.stop 175 schedule gridOrder016) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 76794 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 76794 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [10, 22, 34, 46, 58, 69, 70, 73, 75, 77, 78, 79, 80, 81, 82, 83, 84, 86, 89, 90, 93, 99, 102, 107, 108, 109, 111, 112, 113, 115, 118, 119, 122, 123, 124, 126, 127, 128, 130, 133, 134, 135, 136, 137, 138, 139, 140, 141, 144, 147, 152, 155, 159, 162, 164, 165, 166, 168, 170]

theorem transferred : RawEntry witness split 76794 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 76794 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 76794 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=76794) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (76794+i)) 892 (-2,2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=76794) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 76794 frame ∧
      Highway (fun i => orbit v (76794+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order016
