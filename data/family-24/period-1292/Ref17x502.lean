import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x502 219 0x1000000000100000100200300400000000000000000100200300400500600700000100000000100000100200300000100200000100000100200300000100200000000000000000000100000100200300000100200000100000100000000100200000000000000000000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 8854
#last_grid gridRef17x502 runRef17x502

namespace Ref17x502
def rule := Lift.literal 218 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 160, 162, 165, 169, 171, 172, 173, 174, 175, 176, 179, 183, 185, 188, 192, 194, 195, 197, 205, 206, 207, 208, 209, 214, 216, 217]
def split : Second.Split 15 := ⟨10,10,9,2,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1000000000100000100200300400000000000000000100200300400500600700000100000000100000100200300000100200000100000100200300000100200000000000000000000100000100200300000100200000100000100000000100200000000000000000000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 160, 162, 165, 169, 171, 172, 173, 174, 175, 176, 179, 183, 185, 188, 192, 194, 195, 197, 205, 206, 207, 208, 209, 214, 216, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=218) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 160, 162, 165, 169, 171, 172, 173, 174, 175, 176, 179, 183, 185, 188, 192, 194, 195, 197, 205, 206, 207, 208, 209, 214, 216, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 8854 (start 19) gridRef17x502 := runRef17x502

theorem grid : Lift.gate 219 13 19 frame split 79581
    (Carrier.stop 219 schedule gridRef17x502) = true := by decide +kernel

theorem entered : Lift.Entry rule 79581 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,41,46⟩ 218 19 79581
    (Carrier.stop 219 schedule gridRef17x502) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 79581 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 79581 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 157, 158, 160, 162, 165, 169, 171, 172, 173, 174, 175, 176, 179, 183, 185, 188, 192, 194, 195, 197, 205, 206, 207, 208, 209, 214, 216, 217]

theorem transferred : RawEntry witness split 79581 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 79581 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 79581 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=79581) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (79581+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=79581) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 79581 frame ∧
      Highway (fun i => orbit v (79581+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x502
