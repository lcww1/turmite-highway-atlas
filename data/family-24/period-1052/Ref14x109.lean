import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x109 210 0xd00e00f01000000000100000100000100200300000000000100200300000000100200000000000100000100200000000000100200300400000000100200300000100200300400500000100200000000100000100000100200300400500000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 4574
#last_grid gridRef14x109 runRef14x109

namespace Ref14x109
def rule := Lift.literal 209 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 153, 155, 157, 158, 161, 167, 171, 172, 177, 178, 179, 182, 184, 185, 186, 189, 190, 194, 195, 196, 200, 202, 204, 205]
def split : Second.Split 12 := ⟨0,8,5,9,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00e00f01000000000100000100000100200300000000000100200300000000100200000000000100000100200000000000100200300400000000100200300000100200300400500000100200000000100000100000100200300400500000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 153, 155, 157, 158, 161, 167, 171, 172, 177, 178, 179, 182, 184, 185, 186, 189, 190, 194, 195, 196, 200, 202, 204, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=209) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 153, 155, 157, 158, 161, 167, 171, 172, 177, 178, 179, 182, 184, 185, 186, 189, 190, 194, 195, 196, 200, 202, 204, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 4574 (start 12) gridRef14x109 := runRef14x109

theorem grid : Lift.gate 210 13 12 frame split 38513
    (Carrier.stop 210 schedule gridRef14x109) = true := by decide +kernel

theorem entered : Lift.Entry rule 38513 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-21,34,34⟩ 209 12 38513
    (Carrier.stop 210 schedule gridRef14x109) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38513 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38513 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 153, 155, 157, 158, 161, 167, 171, 172, 177, 178, 179, 182, 184, 185, 186, 189, 190, 194, 195, 196, 200, 202, 204, 205]

theorem transferred : RawEntry witness split 38513 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38513 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38513 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38513) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38513+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38513) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38513 frame ∧
      Highway (fun i => orbit v (38513+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x109
