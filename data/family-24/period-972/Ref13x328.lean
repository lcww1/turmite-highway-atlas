import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x328 239 0xc00000100200000100000100200300400500000100000100200300400500600700000100200000000000000100200000000100200300400000100200000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 35 "" 16384 21908
#last_grid gridRef13x328 runRef13x328

namespace Ref13x328
def rule := Lift.literal 238 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 211, 212, 213, 216, 224, 226, 232, 234, 237]
def split : Second.Split 11 := ⟨2,7,4,6,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-28),.south⟩
def schedule := 0xc00000100200000100000100200300400500000100000100200300400500600700000100200000000000000100200000000100200300400000100200000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 211, 212, 213, 216, 224, 226, 232, 234, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=238) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 211, 212, 213, 216, 224, 226, 232, 234, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 21908 (start 35) gridRef13x328 := runRef13x328

theorem grid : Lift.gate 239 15 35 frame split 156337
    (Carrier.stop 239 schedule gridRef13x328) = true := by decide +kernel

theorem entered : Lift.Entry rule 156337 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-31,61,56⟩ 238 35 156337
    (Carrier.stop 239 schedule gridRef13x328) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 156337 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 156337 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 211, 212, 213, 216, 224, 226, 232, 234, 237]

theorem transferred : RawEntry witness split 156337 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 156337 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 156337 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=156337) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (156337+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=156337) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 156337 frame ∧
      Highway (fun i => orbit v (156337+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x328
