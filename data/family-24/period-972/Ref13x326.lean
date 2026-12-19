import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x326 205 0xc00000100200300000000000000000100000100000000100200000000100000100200300000100000000000100000000100200300000000100200000000100200300000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000100000000100200300400500000100000000100200000000100000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 18 "" 16384 10838
#last_grid gridRef13x326 runRef13x326

namespace Ref13x326
def rule := Lift.literal 204 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 157, 159, 160, 164, 165, 168, 169, 173, 174, 176, 177, 178, 180, 184, 186, 187, 190, 191, 193, 195, 196, 197, 198, 199, 203]
def split : Second.Split 11 := ⟨6,2,9,2,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xc00000100200300000000000000000100000100000000100200000000100000100200300000100000000000100000000100200300000000100200000000100200300000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000100000000100200300400500000100000000100200000000100000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 157, 159, 160, 164, 165, 168, 169, 173, 174, 176, 177, 178, 180, 184, 186, 187, 190, 191, 193, 195, 196, 197, 198, 199, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=204) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 157, 159, 160, 164, 165, 168, 169, 173, 174, 176, 177, 178, 180, 184, 186, 187, 190, 191, 193, 195, 196, 197, 198, 199, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 10838 (start 18) gridRef13x326 := runRef13x326

theorem grid : Lift.gate 205 24 18 frame split 89561
    (Carrier.stop 205 schedule gridRef13x326) = true := by decide +kernel

theorem entered : Lift.Entry rule 89561 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-24,44,51⟩ 204 18 89561
    (Carrier.stop 205 schedule gridRef13x326) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 89561 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 89561 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 157, 159, 160, 164, 165, 168, 169, 173, 174, 176, 177, 178, 180, 184, 186, 187, 190, 191, 193, 195, 196, 197, 198, 199, 203]

theorem transferred : RawEntry witness split 89561 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 89561 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 89561 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=89561) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (89561+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=89561) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 89561 frame ∧
      Highway (fun i => orbit v (89561+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x326
