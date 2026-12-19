import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x230 166 0xc00000100000100000000000100200000000000100000100200300400500600000100200000000100200300000000000100200300000000100200300000000100000100200300400000100200300400500600700800900a00b00000000000100000100000100200000000000000000000100200000000000100200300000000100200300000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 5498
#last_grid gridRef13x230 runRef13x230

namespace Ref13x230
def rule := Lift.literal 165 [11, 24, 37, 50, 63, 75, 77, 81, 82, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 101, 103, 104, 105, 117, 122, 124, 125, 129, 130, 134, 135, 136, 140, 141, 144, 151, 153, 154, 155, 158, 159, 160, 162, 164]
def split : Second.Split 11 := ⟨7,0,9,1,9,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xc00000100000100000000000100200000000000100000100200300400500600000100200000000100200300000000000100200300000000100200300000000100000100200300400000100200300400500600700800900a00b00000000000100000100000100200000000000000000000100200000000000100200300000000100200300000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[11, 24, 37, 50, 63, 75, 77, 81, 82, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 101, 103, 104, 105, 117, 122, 124, 125, 129, 130, 134, 135, 136, 140, 141, 144, 151, 153, 154, 155, 158, 159, 160, 162, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=165) (rs:=[11, 24, 37, 50, 63, 75, 77, 81, 82, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 101, 103, 104, 105, 117, 122, 124, 125, 129, 130, 134, 135, 136, 140, 141, 144, 151, 153, 154, 155, 158, 159, 160, 162, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 5498 (start 15) gridRef13x230 := runRef13x230

theorem grid : Lift.gate 166 14 15 frame split 40945
    (Carrier.stop 166 schedule gridRef13x230) = true := by decide +kernel

theorem entered : Lift.Entry rule 40945 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-14,32,31⟩ 165 15 40945
    (Carrier.stop 166 schedule gridRef13x230) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40945 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40945 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [11, 24, 37, 50, 63, 75, 77, 81, 82, 86, 87, 88, 91, 92, 93, 94, 95, 96, 99, 101, 103, 104, 105, 117, 122, 124, 125, 129, 130, 134, 135, 136, 140, 141, 144, 151, 153, 154, 155, 158, 159, 160, 162, 164]

theorem transferred : RawEntry witness split 40945 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40945 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40945 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=40945) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40945+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=40945) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40945 frame ∧
      Highway (fun i => orbit v (40945+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x230
