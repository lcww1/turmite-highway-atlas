import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x449 236 0x1000000000000100000100000000000100000100200300400000100000000000100200300000000100200300400000000100200300000000100000100000000000100000100000000100000100200000000000100200300000000000000000000100200000100200300000100200300400500600700000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 26 "" 16384 8211
#last_grid gridRef17x449 runRef17x449

namespace Ref17x449
def rule := Lift.literal 235 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 173, 174, 175, 176, 177, 181, 182, 183, 186, 188, 189, 191, 193, 194, 195, 197, 199, 200, 204, 205, 210, 211, 215, 216, 217, 219, 224, 226, 227, 228, 230, 232, 233, 234]
def split : Second.Split 15 := ⟨2,0,1,10,13,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-9),.south⟩
def schedule := 0x1000000000000100000100000000000100000100200300400000100000000000100200300000000100200300400000000100200300000000100000100000000000100000100000000100000100200000000000100200300000000000000000000100200000100200300000100200300400500600700000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 173, 174, 175, 176, 177, 181, 182, 183, 186, 188, 189, 191, 193, 194, 195, 197, 199, 200, 204, 205, 210, 211, 215, 216, 217, 219, 224, 226, 227, 228, 230, 232, 233, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=235) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 173, 174, 175, 176, 177, 181, 182, 183, 186, 188, 189, 191, 193, 194, 195, 197, 199, 200, 204, 205, 210, 211, 215, 216, 217, 219, 224, 226, 227, 228, 230, 232, 233, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 8211 (start 26) gridRef17x449 := runRef17x449

theorem grid : Lift.gate 236 19 26 frame split 60875
    (Carrier.stop 236 schedule gridRef17x449) = true := by decide +kernel

theorem entered : Lift.Entry rule 60875 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-16,37,35⟩ 235 26 60875
    (Carrier.stop 236 schedule gridRef17x449) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60875 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60875 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 173, 174, 175, 176, 177, 181, 182, 183, 186, 188, 189, 191, 193, 194, 195, 197, 199, 200, 204, 205, 210, 211, 215, 216, 217, 219, 224, 226, 227, 228, 230, 232, 233, 234]

theorem transferred : RawEntry witness split 60875 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60875 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60875 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=60875) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60875+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=60875) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60875 frame ∧
      Highway (fun i => orbit v (60875+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x449
