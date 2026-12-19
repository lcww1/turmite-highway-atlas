import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1129 226 0x1000000000100000100000000000100200000100200000100000000000000000000000000100000100000100200000100000100200300400000100200300000100200000000100200300400500000000100200000100000000000100200000000000000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 13271
#last_grid gridRef17x1129 runRef17x1129

namespace Ref17x1129
def rule := Lift.literal 225 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 161, 162, 163, 166, 167, 168, 170, 173, 174, 180, 181, 184, 188, 193, 195, 198, 200, 202, 203, 204, 205, 206, 207, 208, 209, 211, 214, 217, 218, 219, 221, 223, 224]
def split : Second.Split 15 := ⟨7,13,6,5,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000000100000100000000000100200000100200000100000000000000000000000000100000100000100200000100000100200300400000100200300000100200000000100200300400500000000100200000100000000000100200000000000000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 161, 162, 163, 166, 167, 168, 170, 173, 174, 180, 181, 184, 188, 193, 195, 198, 200, 202, 203, 204, 205, 206, 207, 208, 209, 211, 214, 217, 218, 219, 221, 223, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=225) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 161, 162, 163, 166, 167, 168, 170, 173, 174, 180, 181, 184, 188, 193, 195, 198, 200, 202, 203, 204, 205, 206, 207, 208, 209, 211, 214, 217, 218, 219, 221, 223, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 13271 (start 21) gridRef17x1129 := runRef17x1129

theorem grid : Lift.gate 226 13 21 frame split 109387
    (Carrier.stop 226 schedule gridRef17x1129) = true := by decide +kernel

theorem entered : Lift.Entry rule 109387 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-18,43,50⟩ 225 21 109387
    (Carrier.stop 226 schedule gridRef17x1129) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 109387 ≤ 225 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 109387 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 161, 162, 163, 166, 167, 168, 170, 173, 174, 180, 181, 184, 188, 193, 195, 198, 200, 202, 203, 204, 205, 206, 207, 208, 209, 211, 214, 217, 218, 219, 221, 223, 224]

theorem transferred : RawEntry witness split 109387 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 109387 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 109387 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=109387) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (109387+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=109387) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 225 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 109387 frame ∧
      Highway (fun i => orbit v (109387+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=225) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1129
