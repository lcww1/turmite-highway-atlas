import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x736 187 0x1001100000100000100200000100000000100000100200000100000000100200000100200000100000100200000000000000100200300400500000100000100000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 4393
#last_grid gridRef17x736 runRef17x736

namespace Ref17x736
def rule := Lift.literal 186 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 140, 141, 143, 144, 146, 148, 154, 155, 156, 157, 160, 162, 165, 168, 169, 171, 174, 176, 177, 179, 182, 184]
def split : Second.Split 15 := ⟨3,4,0,9,9,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0x1001100000100000100200000100000000100000100200000100000000100200000100200000100000100200000000000000100200300400500000100000100000000100000000000000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 140, 141, 143, 144, 146, 148, 154, 155, 156, 157, 160, 162, 165, 168, 169, 171, 174, 176, 177, 179, 182, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=186) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 140, 141, 143, 144, 146, 148, 154, 155, 156, 157, 160, 162, 165, 168, 169, 171, 174, 176, 177, 179, 182, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 4393 (start 22) gridRef17x736 := runRef17x736

theorem grid : Lift.gate 187 22 22 frame split 39415
    (Carrier.stop 187 schedule gridRef17x736) = true := by decide +kernel

theorem entered : Lift.Entry rule 39415 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-15,32,31⟩ 186 22 39415
    (Carrier.stop 187 schedule gridRef17x736) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39415 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39415 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 139, 140, 141, 143, 144, 146, 148, 154, 155, 156, 157, 160, 162, 165, 168, 169, 171, 174, 176, 177, 179, 182, 184]

theorem transferred : RawEntry witness split 39415 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39415 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39415 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=39415) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39415+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=39415) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39415 frame ∧
      Highway (fun i => orbit v (39415+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x736
