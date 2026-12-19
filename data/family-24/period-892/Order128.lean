import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder128 216 0xb00c00d00e00000000100200000100200300400500000000100000100000100000100000100200300400000100000100000000000100000100200000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300000100000100200000000000100200000100200000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 35 "" 16384 10935
#last_grid gridOrder128 runOrder128

namespace Order128
def rule := Lift.literal 215 [10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 176, 179, 181, 182, 183, 185, 187, 192, 194, 196, 198, 200, 201, 207, 210, 211]
def split : Second.Split 10 := ⟨6,6,3,1,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-26,-17),.south⟩
def schedule := 0xb00c00d00e00000000100200000100200300400500000000100000100000100000100000100200300400000100000100000000000100000100200000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300000100000100200000000000100200000100200000000100200000100000000100200300400500000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 176, 179, 181, 182, 183, 185, 187, 192, 194, 196, 198, 200, 201, 207, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=215) (rs:=[10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 176, 179, 181, 182, 183, 185, 187, 192, 194, 196, 198, 200, 201, 207, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 10935 (start 35) gridOrder128 := runOrder128

theorem grid : Lift.gate 216 13 35 frame split 95995
    (Carrier.stop 216 schedule gridOrder128) = true := by decide +kernel

theorem entered : Lift.Entry rule 95995 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-18,52,47⟩ 215 35 95995
    (Carrier.stop 216 schedule gridOrder128) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95995 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95995 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [10, 22, 34, 46, 58, 69, 75, 76, 78, 81, 82, 85, 88, 89, 90, 93, 95, 99, 110, 122, 134, 146, 158, 169, 175, 176, 179, 181, 182, 183, 185, 187, 192, 194, 196, 198, 200, 201, 207, 210, 211]

theorem transferred : RawEntry witness split 95995 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95995 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95995 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=95995) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95995+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=95995) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95995 frame ∧
      Highway (fun i => orbit v (95995+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order128
