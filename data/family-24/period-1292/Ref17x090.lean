import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x090 234 0x1001100000000100200000100200300400500600700000100000000000000100000100200300000100200000000000000000000100200000100200300400000000000100200300400000100200300000000100200000000100200000100200000000100200000100000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 8788
#last_grid gridRef17x090 runRef17x090

namespace Ref17x090
def rule := Lift.literal 233 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 166, 169, 170, 173, 176, 177, 180, 181, 185, 190, 191, 192, 197, 200, 201, 202, 203, 204, 205, 208, 212, 214, 215, 216, 217, 219, 227, 230, 231]
def split : Second.Split 15 := ⟨0,5,10,12,8,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0x1001100000000100200000100200300400500600700000100000000000000100000100200300000100200000000000000000000100200000100200300400000000000100200300400000100200300000000100200000000100200000100200000000100200000100000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 166, 169, 170, 173, 176, 177, 180, 181, 185, 190, 191, 192, 197, 200, 201, 202, 203, 204, 205, 208, 212, 214, 215, 216, 217, 219, 227, 230, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=233) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 166, 169, 170, 173, 176, 177, 180, 181, 185, 190, 191, 192, 197, 200, 201, 202, 203, 204, 205, 208, 212, 214, 215, 216, 217, 219, 227, 230, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 8788 (start 21) gridRef17x090 := runRef17x090

theorem grid : Lift.gate 234 13 21 frame split 74793
    (Carrier.stop 234 schedule gridRef17x090) = true := by decide +kernel

theorem entered : Lift.Entry rule 74793 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,36,44⟩ 233 21 74793
    (Carrier.stop 234 schedule gridRef17x090) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74793 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74793 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 166, 169, 170, 173, 176, 177, 180, 181, 185, 190, 191, 192, 197, 200, 201, 202, 203, 204, 205, 208, 212, 214, 215, 216, 217, 219, 227, 230, 231]

theorem transferred : RawEntry witness split 74793 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74793 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74793 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=74793) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74793+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=74793) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74793 frame ∧
      Highway (fun i => orbit v (74793+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x090
