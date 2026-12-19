import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x242 166 0xc00d00e00f01001101201301400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000100000000100200300400500000100000000100200000000100000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 18 "" 16384 5720
#last_grid gridRef13x242 runRef13x242

namespace Ref13x242
def rule := Lift.literal 165 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 156]
def split : Second.Split 11 := ⟨6,9,9,2,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xc00d00e00f01001101201301400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000100000000100200300400500000100000000100200000000100000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=165) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 5720 (start 18) gridRef13x242 := runRef13x242

theorem grid : Lift.gate 166 18 18 frame split 50001
    (Carrier.stop 166 schedule gridRef13x242) = true := by decide +kernel

theorem entered : Lift.Entry rule 50001 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-18,37,42⟩ 165 18 50001
    (Carrier.stop 166 schedule gridRef13x242) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50001 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50001 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105]

theorem transferred : RawEntry witness split 50001 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50001 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50001 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=50001) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50001+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=50001) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50001 frame ∧
      Highway (fun i => orbit v (50001+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x242
