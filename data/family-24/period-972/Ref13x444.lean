import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x444 191 0xc00000100200000100200300400500000100000000000000100200300400000100200300000000100000000000100000000000000000000000100000000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000000100200300400500600700800900000100000000000000100200000000000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 6326
#last_grid gridRef13x444 runRef13x444

namespace Ref13x444
def rule := Lift.literal 190 [11, 24, 37, 50, 63, 75, 81, 82, 83, 86, 87, 88, 89, 91, 101, 102, 103, 104, 105, 117, 130, 143, 150, 151, 153, 154, 155, 156, 157, 158, 159, 161, 162, 163, 165, 166, 170, 175, 176, 177, 178, 180, 186, 189]
def split : Second.Split 11 := ⟨3,7,0,5,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-17),.east⟩
def schedule := 0xc00000100200000100200300400500000100000000000000100200300400000100200300000000100000000000100000000000000000000000100000000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000000100200300400500600700800900000100000000000000100200000000000100200300400500000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[11, 24, 37, 50, 63, 75, 81, 82, 83, 86, 87, 88, 89, 91, 101, 102, 103, 104, 105, 117, 130, 143, 150, 151, 153, 154, 155, 156, 157, 158, 159, 161, 162, 163, 165, 166, 170, 175, 176, 177, 178, 180, 186, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=190) (rs:=[11, 24, 37, 50, 63, 75, 81, 82, 83, 86, 87, 88, 89, 91, 101, 102, 103, 104, 105, 117, 130, 143, 150, 151, 153, 154, 155, 156, 157, 158, 159, 161, 162, 163, 165, 166, 170, 175, 176, 177, 178, 180, 186, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 6326 (start 22) gridRef13x444 := runRef13x444

theorem grid : Lift.gate 191 17 22 frame split 58546
    (Carrier.stop 191 schedule gridRef13x444) = true := by decide +kernel

theorem entered : Lift.Entry rule 58546 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-22,39,43⟩ 190 22 58546
    (Carrier.stop 191 schedule gridRef13x444) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58546 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58546 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [11, 24, 37, 50, 63, 75, 81, 82, 83, 86, 87, 88, 89, 91, 101, 102, 103, 104, 105, 117, 130, 143, 150, 151, 153, 154, 155, 156, 157, 158, 159, 161, 162, 163, 165, 166, 170, 175, 176, 177, 178, 180, 186, 189]

theorem transferred : RawEntry witness split 58546 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58546 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58546 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=58546) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58546+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=58546) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58546 frame ∧
      Highway (fun i => orbit v (58546+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x444
