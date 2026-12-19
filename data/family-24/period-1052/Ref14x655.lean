import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x655 194 0xd00e00f00000100000100200000100000000100000000000000000100000100000000100000100200000000100200300400000000100200300000000000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 5254
#last_grid gridRef14x655 runRef14x655

namespace Ref14x655
def rule := Lift.literal 193 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 159, 160, 165, 166, 169, 171, 172, 174, 176, 177, 178, 179, 180, 182, 183, 185, 188, 190]
def split : Second.Split 12 := ⟨4,6,5,5,4,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00e00f00000100000100200000100000000100000000000000000100000100000000100000100200000000100200300400000000100200300000000000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 159, 160, 165, 166, 169, 171, 172, 174, 176, 177, 178, 179, 180, 182, 183, 185, 188, 190]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=193) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 159, 160, 165, 166, 169, 171, 172, 174, 176, 177, 178, 179, 180, 182, 183, 185, 188, 190]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 5254 (start 16) gridRef14x655 := runRef14x655

theorem grid : Lift.gate 194 13 16 frame split 39313
    (Carrier.stop 194 schedule gridRef14x655) = true := by decide +kernel

theorem entered : Lift.Entry rule 39313 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-19,34,32⟩ 193 16 39313
    (Carrier.stop 194 schedule gridRef14x655) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39313 ≤ 193 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39313 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 190 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 159, 160, 165, 166, 169, 171, 172, 174, 176, 177, 178, 179, 180, 182, 183, 185, 188, 190]

theorem transferred : RawEntry witness split 39313 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39313 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39313 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39313) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39313+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39313) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 193 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39313 frame ∧
      Highway (fun i => orbit v (39313+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=193) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x655
