import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1147 238 0x1001101201300000100200000100200300000000100000100000000000000000000000100000000000100200000100000100000100200000000100000000000100000100200000000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 4670
#last_grid gridRef17x1147 runRef17x1147

namespace Ref17x1147
def rule := Lift.literal 237 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 191, 194, 196, 197, 198, 200, 201, 204, 206, 208, 211, 212, 213, 215, 216, 217, 218, 219, 220, 221, 223, 225, 226, 230, 233]
def split : Second.Split 15 := ⟨5,1,11,7,12,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1001101201300000100200000100200300000000100000100000000000000000000000100000000000100200000100000100000100200000000100000000000100000100200000000000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 191, 194, 196, 197, 198, 200, 201, 204, 206, 208, 211, 212, 213, 215, 216, 217, 218, 219, 220, 221, 223, 225, 226, 230, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=237) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 191, 194, 196, 197, 198, 200, 201, 204, 206, 208, 211, 212, 213, 215, 216, 217, 218, 219, 220, 221, 223, 225, 226, 230, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 4670 (start 23) gridRef17x1147 := runRef17x1147

theorem grid : Lift.gate 238 15 23 frame split 54022
    (Carrier.stop 238 schedule gridRef17x1147) = true := by decide +kernel

theorem entered : Lift.Entry rule 54022 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-22,30,42⟩ 237 23 54022
    (Carrier.stop 238 schedule gridRef17x1147) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54022 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54022 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 190, 191, 194, 196, 197, 198, 200, 201, 204, 206, 208, 211, 212, 213, 215, 216, 217, 218, 219, 220, 221, 223, 225, 226, 230, 233]

theorem transferred : RawEntry witness split 54022 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54022 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54022 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=54022) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54022+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=54022) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54022 frame ∧
      Highway (fun i => orbit v (54022+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1147
