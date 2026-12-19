import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x508 234 0xc00d00000000000000000100200300400500000000000000000000100200000000100000000100000000100000100200000000000000100200300400000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 33 "" 16384 17930
#last_grid gridRef13x508 runRef13x508

namespace Ref13x508
def rule := Lift.literal 233 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 198, 199, 200, 201, 204, 206, 207, 209, 210, 212, 213, 216, 217, 218, 219, 220, 221, 227, 228, 229, 230, 231]
def split : Second.Split 11 := ⟨4,2,4,4,7,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-28),.south⟩
def schedule := 0xc00d00000000000000000100200300400500000000000000000000100200000000100000000100000000100000100200000000000000100200300400000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 198, 199, 200, 201, 204, 206, 207, 209, 210, 212, 213, 216, 217, 218, 219, 220, 221, 227, 228, 229, 230, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=233) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 198, 199, 200, 201, 204, 206, 207, 209, 210, 212, 213, 216, 217, 218, 219, 220, 221, 227, 228, 229, 230, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 17930 (start 33) gridRef13x508 := runRef13x508

theorem grid : Lift.gate 234 20 33 frame split 135681
    (Carrier.stop 234 schedule gridRef13x508) = true := by decide +kernel

theorem entered : Lift.Entry rule 135681 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-36,59,59⟩ 233 33 135681
    (Carrier.stop 234 schedule gridRef13x508) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 135681 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 135681 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 198, 199, 200, 201, 204, 206, 207, 209, 210, 212, 213, 216, 217, 218, 219, 220, 221, 227, 228, 229, 230, 231]

theorem transferred : RawEntry witness split 135681 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 135681 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 135681 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=135681) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (135681+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=135681) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 135681 frame ∧
      Highway (fun i => orbit v (135681+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x508
