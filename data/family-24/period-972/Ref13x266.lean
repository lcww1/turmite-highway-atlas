import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x266 175 0xc00d00e00f00000000100000100200000000100200000000000100200000000100000000100000100200000100200300400500000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000100200000000100000100000100200300000100000100000000100200000100200300400000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 24 "" 16384 5168
#last_grid gridRef13x266 runRef13x266

namespace Ref13x266
def rule := Lift.literal 174 [11, 24, 37, 50, 63, 75, 76, 81, 84, 85, 87, 89, 93, 95, 97, 98, 101, 102, 103, 104, 117, 130, 140, 146, 149, 151, 152, 154, 155, 158, 159, 160, 163, 164, 167, 169, 170]
def split : Second.Split 11 := ⟨6,7,9,2,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-10),.south⟩
def schedule := 0xc00d00e00f00000000100000100200000000100200000000000100200000000100000000100000100200000100200300400500000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000100200000000100000100000100200300000100000100000000100200000100200300400000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[11, 24, 37, 50, 63, 75, 76, 81, 84, 85, 87, 89, 93, 95, 97, 98, 101, 102, 103, 104, 117, 130, 140, 146, 149, 151, 152, 154, 155, 158, 159, 160, 163, 164, 167, 169, 170]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=174) (rs:=[11, 24, 37, 50, 63, 75, 76, 81, 84, 85, 87, 89, 93, 95, 97, 98, 101, 102, 103, 104, 117, 130, 140, 146, 149, 151, 152, 154, 155, 158, 159, 160, 163, 164, 167, 169, 170]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 5168 (start 24) gridRef13x266 := runRef13x266

theorem grid : Lift.gate 175 13 24 frame split 48145
    (Carrier.stop 175 schedule gridRef13x266) = true := by decide +kernel

theorem entered : Lift.Entry rule 48145 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-11,40,34⟩ 174 24 48145
    (Carrier.stop 175 schedule gridRef13x266) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48145 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48145 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [11, 24, 37, 50, 63, 75, 76, 81, 84, 85, 87, 89, 93, 95, 97, 98, 101, 102, 103, 104, 117, 130, 140, 146, 149, 151, 152, 154, 155, 158, 159, 160, 163, 164, 167, 169, 170]

theorem transferred : RawEntry witness split 48145 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48145 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48145 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48145) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48145+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=48145) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48145 frame ∧
      Highway (fun i => orbit v (48145+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x266
