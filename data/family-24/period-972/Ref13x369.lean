import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x369 191 0xc00000000100000100000100200000100000100000000000000100000100200300400500000000000100000000100200300000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000100000000100200300400500000100000000100200000000100000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 7560
#last_grid gridRef13x369 runRef13x369

namespace Ref13x369
def rule := Lift.literal 190 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 157, 161, 162, 164, 165, 166, 172, 174, 175, 176, 177, 179, 181, 184, 186, 188, 189]
def split : Second.Split 11 := ⟨3,0,9,5,9,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xc00000000100000100000100200000100000100000000000000100000100200300400500000000000100000000100200300000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000100000000100200300400500000100000000100200000000100000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 157, 161, 162, 164, 165, 166, 172, 174, 175, 176, 177, 179, 181, 184, 186, 188, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=190) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 157, 161, 162, 164, 165, 166, 172, 174, 175, 176, 177, 179, 181, 184, 186, 188, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 7560 (start 19) gridRef13x369 := runRef13x369

theorem grid : Lift.gate 191 25 19 frame split 65549
    (Carrier.stop 191 schedule gridRef13x369) = true := by decide +kernel

theorem entered : Lift.Entry rule 65549 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-25,37,49⟩ 190 19 65549
    (Carrier.stop 191 schedule gridRef13x369) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65549 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65549 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 157, 161, 162, 164, 165, 166, 172, 174, 175, 176, 177, 179, 181, 184, 186, 188, 189]

theorem transferred : RawEntry witness split 65549 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65549 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65549 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=65549) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65549+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=65549) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65549 frame ∧
      Highway (fun i => orbit v (65549+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x369
