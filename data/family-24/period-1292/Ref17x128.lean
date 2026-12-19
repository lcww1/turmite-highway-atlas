import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x128 225 0x1001100000000100000000000000100000100200000000100200300000100000000100000000100200000100200000000100200000100000100200300400000100200300400000100200300400000100200300400500600700000000000100200300400000100200000000000000000000100200000100000100200000000100200300400500600700000000100000100000100000000000100000000100200300000100000100000000000100200300000000000000000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 6629
#last_grid gridRef17x128 runRef17x128

namespace Ref17x128
def rule := Lift.literal 224 [15, 32, 49, 66, 83, 101, 102, 103, 104, 105, 106, 107, 111, 112, 113, 115, 117, 121, 122, 124, 125, 126, 128, 130, 132, 133, 141, 142, 145, 147, 150, 151, 152, 153, 154, 155, 158, 163, 164, 165, 173, 178, 183, 188, 190, 193, 194, 197, 200, 201, 203, 204, 206, 210, 211, 214, 216, 217, 218, 219, 221, 222]
def split : Second.Split 15 := ⟨12,5,15,0,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-3),.south⟩
def schedule := 0x1001100000000100000000000000100000100200000000100200300000100000000100000000100200000100200000000100200000100000100200300400000100200300400000100200300400000100200300400500600700000000000100200300400000100200000000000000000000100200000100000100200000000100200300400500600700000000100000100000100000000000100000000100200300000100000100000000000100200300000000000000000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[15, 32, 49, 66, 83, 101, 102, 103, 104, 105, 106, 107, 111, 112, 113, 115, 117, 121, 122, 124, 125, 126, 128, 130, 132, 133, 141, 142, 145, 147, 150, 151, 152, 153, 154, 155, 158, 163, 164, 165, 173, 178, 183, 188, 190, 193, 194, 197, 200, 201, 203, 204, 206, 210, 211, 214, 216, 217, 218, 219, 221, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=224) (rs:=[15, 32, 49, 66, 83, 101, 102, 103, 104, 105, 106, 107, 111, 112, 113, 115, 117, 121, 122, 124, 125, 126, 128, 130, 132, 133, 141, 142, 145, 147, 150, 151, 152, 153, 154, 155, 158, 163, 164, 165, 173, 178, 183, 188, 190, 193, 194, 197, 200, 201, 203, 204, 206, 210, 211, 214, 216, 217, 218, 219, 221, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 6629 (start 22) gridRef17x128 := runRef17x128

theorem grid : Lift.gate 225 25 22 frame split 64091
    (Carrier.stop 225 schedule gridRef17x128) = true := by decide +kernel

theorem entered : Lift.Entry rule 64091 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-16,40,35⟩ 224 22 64091
    (Carrier.stop 225 schedule gridRef17x128) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64091 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64091 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [15, 32, 49, 66, 83, 101, 102, 103, 104, 105, 106, 107, 111, 112, 113, 115, 117, 121, 122, 124, 125, 126, 128, 130, 132, 133, 141, 142, 145, 147, 150, 151, 152, 153, 154, 155, 158, 163, 164, 165, 173, 178, 183, 188, 190, 193, 194, 197, 200, 201, 203, 204, 206, 210, 211, 214, 216, 217, 218, 219, 221, 222]

theorem transferred : RawEntry witness split 64091 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64091 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64091 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=64091) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64091+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=64091) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64091 frame ∧
      Highway (fun i => orbit v (64091+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x128
