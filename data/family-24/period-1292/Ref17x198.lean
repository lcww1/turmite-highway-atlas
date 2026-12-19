import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x198 237 0x1001101201300000100000100000000000000100000000100200300000000100000000000100000000000000000000100000000100200000000100000100000100200300400000100200000100000000100000000000100000100200300000000100200000000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 14081
#last_grid gridRef17x198 runRef17x198

namespace Ref17x198
def rule := Lift.literal 236 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 190, 195, 197, 199, 200, 203, 204, 206, 207, 208, 209, 210, 211, 213, 214, 215, 217, 218, 222, 223, 225, 226, 227, 228, 230, 232]
def split : Second.Split 15 := ⟨0,12,6,12,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0x1001101201300000100000100000000000000100000000100200300000000100000000000100000000000000000000100000000100200000000100000100000100200300400000100200000100000000100000000000100000100200300000000100200000000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 190, 195, 197, 199, 200, 203, 204, 206, 207, 208, 209, 210, 211, 213, 214, 215, 217, 218, 222, 223, 225, 226, 227, 228, 230, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=236) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 190, 195, 197, 199, 200, 203, 204, 206, 207, 208, 209, 210, 211, 213, 214, 215, 217, 218, 222, 223, 225, 226, 227, 228, 230, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 14081 (start 19) gridRef17x198 := runRef17x198

theorem grid : Lift.gate 237 13 19 frame split 100999
    (Carrier.stop 237 schedule gridRef17x198) = true := by decide +kernel

theorem entered : Lift.Entry rule 100999 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-22,35,50⟩ 236 19 100999
    (Carrier.stop 237 schedule gridRef17x198) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100999 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100999 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 190, 195, 197, 199, 200, 203, 204, 206, 207, 208, 209, 210, 211, 213, 214, 215, 217, 218, 222, 223, 225, 226, 227, 228, 230, 232]

theorem transferred : RawEntry witness split 100999 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100999 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100999 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=100999) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100999+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=100999) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100999 frame ∧
      Highway (fun i => orbit v (100999+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x198
