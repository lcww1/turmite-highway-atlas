import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x350 184 0xc00d00e00000100200300000000100200000000100200300000100200300400000000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000100000000100200300400500000100000000100200000000100000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 18 "" 16384 6424
#last_grid gridRef13x350 runRef13x350

namespace Ref13x350
def rule := Lift.literal 183 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 156, 159, 160, 161, 162, 167, 171, 172, 175, 176, 180]
def split : Second.Split 11 := ⟨6,0,9,2,9,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xc00d00e00000100200300000000100200000000100200300000100200300400000000000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000000100200000000100000000100200300400500000100000000100200000000100000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 156, 159, 160, 161, 162, 167, 171, 172, 175, 176, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=183) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 156, 159, 160, 161, 162, 167, 171, 172, 175, 176, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 6424 (start 18) gridRef13x350 := runRef13x350

theorem grid : Lift.gate 184 21 18 frame split 55501
    (Carrier.stop 184 schedule gridRef13x350) = true := by decide +kernel

theorem entered : Lift.Entry rule 55501 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-21,37,45⟩ 183 18 55501
    (Carrier.stop 184 schedule gridRef13x350) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55501 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55501 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 86, 87, 89, 95, 96, 98, 99, 102, 103, 104, 105, 117, 130, 143, 156, 159, 160, 161, 162, 167, 171, 172, 175, 176, 180]

theorem transferred : RawEntry witness split 55501 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55501 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55501 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=55501) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55501+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=55501) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55501 frame ∧
      Highway (fun i => orbit v (55501+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x350
