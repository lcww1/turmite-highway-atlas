import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x517 216 0xd00000100200300000100000000100000000100000100000000100200000000000100000100000000000100000000100200000100000000000100200300400500600000000100200300400500600700800900000000100000000000100200300000000000100000000100200300000100000000000000100000000000100000100200300000100200300400500000000000100000000000000100000000100200300000000000000100000000100000000000000000000000000100200300400500600700000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 33 "" 16384 19738
#last_grid gridRef14x517 runRef14x517

namespace Ref14x517
def rule := Lift.literal 215 [12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 178, 179, 180, 182, 185, 186, 188, 189, 190, 192, 194, 195, 196, 199, 200, 202, 204, 205, 207, 208, 210, 214]
def split : Second.Split 12 := ⟨6,4,2,3,6,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-8),.south⟩
def schedule := 0xd00000100200300000100000000100000000100000100000000100200000000000100000100000000000100000000100200000100000000000100200300400500600000000100200300400500600700800900000000100000000000100200300000000000100000000100200300000100000000000000100000000000100000100200300000100200300400500000000000100000000000000100000000100200300000000000000100000000100000000000000000000000000100200300400500600700000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 178, 179, 180, 182, 185, 186, 188, 189, 190, 192, 194, 195, 196, 199, 200, 202, 204, 205, 207, 208, 210, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=215) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 178, 179, 180, 182, 185, 186, 188, 189, 190, 192, 194, 195, 196, 199, 200, 202, 204, 205, 207, 208, 210, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 19738 (start 33) gridRef14x517 := runRef14x517

theorem grid : Lift.gate 216 25 33 frame split 118457
    (Carrier.stop 216 schedule gridRef14x517) = true := by decide +kernel

theorem entered : Lift.Entry rule 118457 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-21,48,52⟩ 215 33 118457
    (Carrier.stop 216 schedule gridRef14x517) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 118457 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 118457 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 178, 179, 180, 182, 185, 186, 188, 189, 190, 192, 194, 195, 196, 199, 200, 202, 204, 205, 207, 208, 210, 214]

theorem transferred : RawEntry witness split 118457 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 118457 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 118457 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=118457) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (118457+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=118457) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 118457 frame ∧
      Highway (fun i => orbit v (118457+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x517
