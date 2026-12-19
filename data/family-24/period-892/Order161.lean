import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder161 210 0xb00000000100000100200300000000100000100000000000100000100200300400000100000100000000000100000100200000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300000100000100200000000000100200000100200000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 31 "" 16384 8647
#last_grid gridOrder161 runOrder161

namespace Order161
def rule := Lift.literal 209 [10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 176, 179, 181, 182, 183, 185, 187, 192, 194, 195, 196, 198, 200, 201, 205, 207, 208]
def split : Second.Split 10 := ⟨6,3,3,1,5,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-24,-15),.south⟩
def schedule := 0xb00000000100000100200300000000100000100000000000100000100200300400000100000100000000000100000100200000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300000100000100200000000000100200000100200000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 176, 179, 181, 182, 183, 185, 187, 192, 194, 195, 196, 198, 200, 201, 205, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=209) (rs:=[10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 176, 179, 181, 182, 183, 185, 187, 192, 194, 195, 196, 198, 200, 201, 205, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 8647 (start 31) gridOrder161 := runOrder161

theorem grid : Lift.gate 210 13 31 frame split 81103
    (Carrier.stop 210 schedule gridOrder161) = true := by decide +kernel

theorem entered : Lift.Entry rule 81103 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-16,48,45⟩ 209 31 81103
    (Carrier.stop 210 schedule gridOrder161) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 81103 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 81103 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 176, 179, 181, 182, 183, 185, 187, 192, 194, 195, 196, 198, 200, 201, 205, 207, 208]

theorem transferred : RawEntry witness split 81103 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 81103 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 81103 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=81103) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (81103+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=81103) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 81103 frame ∧
      Highway (fun i => orbit v (81103+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order161
