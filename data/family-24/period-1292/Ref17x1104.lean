import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1104 225 0x1000000000100200300400000100200300000100200300400000000000100000000000000000100000000100200300000100000000000000100000100000100000100200000000000100200000100000100200000100200300000100200300400500600700000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 6209
#last_grid gridRef17x1104 runRef17x1104

namespace Ref17x1104
def rule := Lift.literal 224 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 174, 177, 178, 179, 182, 184, 186, 188, 189, 190, 191, 193, 197, 198, 200, 201, 202, 203, 204, 206, 207, 208, 213, 217, 222, 223]
def split : Second.Split 15 := ⟨4,13,0,8,0,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-5),.south⟩
def schedule := 0x1000000000100200300400000100200300000100200300400000000000100000000000000000100000000100200300000100000000000000100000100000100000100200000000000100200000100000100200000100200300000100200300400500600700000000000000000100200000000000100200000100200000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 174, 177, 178, 179, 182, 184, 186, 188, 189, 190, 191, 193, 197, 198, 200, 201, 202, 203, 204, 206, 207, 208, 213, 217, 222, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=224) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 174, 177, 178, 179, 182, 184, 186, 188, 189, 190, 191, 193, 197, 198, 200, 201, 202, 203, 204, 206, 207, 208, 213, 217, 222, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 6209 (start 22) gridRef17x1104 := runRef17x1104

theorem grid : Lift.gate 225 22 22 frame split 46471
    (Carrier.stop 225 schedule gridRef17x1104) = true := by decide +kernel

theorem entered : Lift.Entry rule 46471 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-15,33,32⟩ 224 22 46471
    (Carrier.stop 225 schedule gridRef17x1104) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46471 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46471 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 223 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 135, 137, 141, 142, 145, 148, 149, 150, 153, 154, 155, 156, 157, 165, 169, 172, 174, 177, 178, 179, 182, 184, 186, 188, 189, 190, 191, 193, 197, 198, 200, 201, 202, 203, 204, 206, 207, 208, 213, 217, 222, 223]

theorem transferred : RawEntry witness split 46471 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46471 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46471 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=46471) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46471+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=46471) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46471 frame ∧
      Highway (fun i => orbit v (46471+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1104
