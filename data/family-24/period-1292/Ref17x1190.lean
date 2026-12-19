import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1190 209 0x1001101201300000000000000000100000100200000000000100000000000100000000000100000100000000100000000100200000000100000100200000100000100200300400000000100000100000000100200300400000000000000100000100000100200000000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 10881
#last_grid gridRef17x1190 runRef17x1190

namespace Ref17x1190
def rule := Lift.literal 208 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 155, 156, 158, 160, 161, 166, 168, 171, 173, 174, 177, 178, 180, 181, 183, 185, 186, 187, 189, 190, 191, 193, 194, 195, 198, 200, 201, 202, 203, 204]
def split : Second.Split 15 := ⟨5,4,6,7,9,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1001101201300000000000000000100000100200000000000100000000000100000000000100000100000000100000000100200000000100000100200000100000100200300400000000100000100000000100200300400000000000000100000100000100200000000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 209 schedule :=
  Lift.checked (k:=208) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 155, 156, 158, 160, 161, 166, 168, 171, 173, 174, 177, 178, 180, 181, 183, 185, 186, 187, 189, 190, 191, 193, 194, 195, 198, 200, 201, 202, 203, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=208) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 155, 156, 158, 160, 161, 166, 168, 171, 173, 174, 177, 178, 180, 181, 183, 185, 186, 187, 189, 190, 191, 193, 194, 195, 198, 200, 201, 202, 203, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 209 schedule 10881 (start 21) gridRef17x1190 := runRef17x1190

theorem grid : Lift.gate 209 13 21 frame split 83579
    (Carrier.stop 209 schedule gridRef17x1190) = true := by decide +kernel

theorem entered : Lift.Entry rule 83579 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,41,45⟩ 208 21 83579
    (Carrier.stop 209 schedule gridRef17x1190) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83579 ≤ 208 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83579 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 140, 143, 145, 147, 148, 149, 150, 155, 156, 158, 160, 161, 166, 168, 171, 173, 174, 177, 178, 180, 181, 183, 185, 186, 187, 189, 190, 191, 193, 194, 195, 198, 200, 201, 202, 203, 204]

theorem transferred : RawEntry witness split 83579 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83579 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83579 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=83579) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83579+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=83579) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 208 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83579 frame ∧
      Highway (fun i => orbit v (83579+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=208) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1190
