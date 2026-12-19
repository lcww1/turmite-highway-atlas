import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x233 227 0x1000000000100000100000000000100200000100200000000000100200000000100000100200300000000000100200000100200300400000100200000100000000100000000000100000100200300000000100200000000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 10295
#last_grid gridRef17x233 runRef17x233

namespace Ref17x233
def rule := Lift.literal 226 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 190, 195, 198, 199, 200, 204, 206, 207, 210, 211, 212, 215, 218, 219, 220, 222, 224, 225]
def split : Second.Split 15 := ⟨11,13,6,1,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1000000000100000100000000000100200000100200000000000100200000000100000100200300000000000100200000100200300400000100200000100000000100000000000100000100200300000000100200000000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 190, 195, 198, 199, 200, 204, 206, 207, 210, 211, 212, 215, 218, 219, 220, 222, 224, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=226) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 190, 195, 198, 199, 200, 204, 206, 207, 210, 211, 212, 215, 218, 219, 220, 222, 224, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 10295 (start 19) gridRef17x233 := runRef17x233

theorem grid : Lift.gate 227 14 19 frame split 82215
    (Carrier.stop 227 schedule gridRef17x233) = true := by decide +kernel

theorem entered : Lift.Entry rule 82215 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-21,35,47⟩ 226 19 82215
    (Carrier.stop 227 schedule gridRef17x233) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82215 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82215 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 190, 195, 198, 199, 200, 204, 206, 207, 210, 211, 212, 215, 218, 219, 220, 222, 224, 225]

theorem transferred : RawEntry witness split 82215 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82215 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82215 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=82215) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82215+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=82215) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 82215 frame ∧
      Highway (fun i => orbit v (82215+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x233
