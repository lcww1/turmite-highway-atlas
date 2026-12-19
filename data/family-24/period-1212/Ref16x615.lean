import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x615 211 0xf01000000000000100000100000100000100200300400000000000000100200300400000000100200000100200000100000000100200000100000100000100200300000000000000000000000000100000000000000100000000000000100000000100200300000100000100200300400000000000000100200300000000100000000000000000000100000000100200300400000000000000000100000100200000000100000000000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 7034
#last_grid gridRef16x615 runRef16x615

namespace Ref16x615
def rule := Lift.literal 210 [14, 30, 46, 62, 78, 95, 97, 98, 99, 100, 102, 103, 106, 108, 109, 110, 111, 112, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 132, 133, 134, 135, 140, 142, 146, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 170, 172, 174, 177, 178, 180, 183, 186, 187, 192, 193, 194, 195, 200, 202, 204, 206, 207, 208]
def split : Second.Split 14 := ⟨3,2,0,8,10,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-4),.south⟩
def schedule := 0xf01000000000000100000100000100000100200300400000000000000100200300400000000100200000100200000100000000100200000100000100000100200300000000000000000000000000100000000000000100000000000000100000000100200300000100000100200300400000000000000100200300000000100000000000000000000100000000100200300400000000000000000100000100200000000100000000000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 211 schedule :=
  Lift.checked (k:=210) (rs:=[14, 30, 46, 62, 78, 95, 97, 98, 99, 100, 102, 103, 106, 108, 109, 110, 111, 112, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 132, 133, 134, 135, 140, 142, 146, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 170, 172, 174, 177, 178, 180, 183, 186, 187, 192, 193, 194, 195, 200, 202, 204, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=210) (rs:=[14, 30, 46, 62, 78, 95, 97, 98, 99, 100, 102, 103, 106, 108, 109, 110, 111, 112, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 132, 133, 134, 135, 140, 142, 146, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 170, 172, 174, 177, 178, 180, 183, 186, 187, 192, 193, 194, 195, 200, 202, 204, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 211 schedule 7034 (start 24) gridRef16x615 := runRef16x615

theorem grid : Lift.gate 211 23 24 frame split 49821
    (Carrier.stop 211 schedule gridRef16x615) = true := by decide +kernel

theorem entered : Lift.Entry rule 49821 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-15,36,35⟩ 210 24 49821
    (Carrier.stop 211 schedule gridRef16x615) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49821 ≤ 210 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49821 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [14, 30, 46, 62, 78, 95, 97, 98, 99, 100, 102, 103, 106, 108, 109, 110, 111, 112, 117, 118, 120, 121, 122, 123, 124, 125, 127, 128, 132, 133, 134, 135, 140, 142, 146, 147, 149, 150, 151, 152, 154, 155, 156, 157, 159, 160, 161, 162, 163, 164, 165, 166, 170, 172, 174, 177, 178, 180, 183, 186, 187, 192, 193, 194, 195, 200, 202, 204, 206, 207, 208]

theorem transferred : RawEntry witness split 49821 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49821 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49821 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=49821) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49821+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=49821) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 210 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49821 frame ∧
      Highway (fun i => orbit v (49821+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=210) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x615
