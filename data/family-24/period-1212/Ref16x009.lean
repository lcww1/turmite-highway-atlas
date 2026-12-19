import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x009 205 0xf00000000100200000100000100000000100000000100000000100000000100200000000000100200300400500600000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 7800
#last_grid gridRef16x009 runRef16x009

namespace Ref16x009
def rule := Lift.literal 204 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 180, 181, 182, 185, 186, 188, 189, 191, 192, 194, 195, 197, 199, 202, 203]
def split : Second.Split 14 := ⟨0,0,9,11,12,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,1),.east⟩
def schedule := 0xf00000000100200000100000100000000100000000100000000100000000100200000000000100200300400500600000100200300000000000100000100200000000000000100200000000100000100000100000000100000100000100200000000000100200300000000000100200300400000000000100000100200300000000100000100200300400500600700000100000000000000100200000000100200300000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 180, 181, 182, 185, 186, 188, 189, 191, 192, 194, 195, 197, 199, 202, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=204) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 180, 181, 182, 185, 186, 188, 189, 191, 192, 194, 195, 197, 199, 202, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 7800 (start 22) gridRef16x009 := runRef16x009

theorem grid : Lift.gate 205 31 22 frame split 69598
    (Carrier.stop 205 schedule gridRef16x009) = true := by decide +kernel

theorem entered : Lift.Entry rule 69598 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-18,41,44⟩ 204 22 69598
    (Carrier.stop 205 schedule gridRef16x009) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69598 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69598 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [14, 30, 46, 62, 78, 93, 94, 95, 96, 100, 101, 104, 105, 106, 107, 109, 117, 119, 120, 124, 126, 127, 128, 133, 134, 135, 139, 140, 141, 144, 146, 148, 149, 151, 153, 155, 156, 159, 160, 161, 162, 165, 167, 168, 169, 173, 180, 181, 182, 185, 186, 188, 189, 191, 192, 194, 195, 197, 199, 202, 203]

theorem transferred : RawEntry witness split 69598 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69598 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69598 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=69598) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69598+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=69598) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69598 frame ∧
      Highway (fun i => orbit v (69598+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x009
