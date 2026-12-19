import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x784 205 0xe00000100000100200300000100000000100200000000000000100200300400500600000100000000100200000000000100000100000100000000100000000100200300400000000100000100200000100200300000100000100200300000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 26 "" 16384 14578
#last_grid gridRef15x784 runRef15x784

namespace Ref15x784
def rule := Lift.literal 204 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 152, 155, 157, 158, 163, 164, 166, 167, 169, 171, 173, 174, 175, 178, 179, 181, 188, 189, 190, 191, 194, 195, 197, 201, 203]
def split : Second.Split 13 := ⟨6,3,13,4,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-1),.east⟩
def schedule := 0xe00000100000100200300000100000000100200000000000000100200300400500600000100000000100200000000000100000100000100000000100000000100200300400000000100000100200000100200300000100000100200300000100000100200000100000100000100000100000100200300400000100200300400000000100000100200300400000100000100000000000100000100000000100200300000000100200300000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 152, 155, 157, 158, 163, 164, 166, 167, 169, 171, 173, 174, 175, 178, 179, 181, 188, 189, 190, 191, 194, 195, 197, 201, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=204) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 152, 155, 157, 158, 163, 164, 166, 167, 169, 171, 173, 174, 175, 178, 179, 181, 188, 189, 190, 191, 194, 195, 197, 201, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 14578 (start 26) gridRef15x784 := runRef15x784

theorem grid : Lift.gate 205 35 26 frame split 102942
    (Carrier.stop 205 schedule gridRef15x784) = true := by decide +kernel

theorem entered : Lift.Entry rule 102942 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-24,48,46⟩ 204 26 102942
    (Carrier.stop 205 schedule gridRef15x784) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 102942 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 102942 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 95, 96, 100, 101, 103, 105, 106, 107, 109, 111, 116, 118, 119, 124, 129, 131, 133, 135, 137, 140, 142, 146, 148, 152, 155, 157, 158, 163, 164, 166, 167, 169, 171, 173, 174, 175, 178, 179, 181, 188, 189, 190, 191, 194, 195, 197, 201, 203]

theorem transferred : RawEntry witness split 102942 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 102942 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 102942 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=102942) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (102942+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=102942) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 102942 frame ∧
      Highway (fun i => orbit v (102942+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x784
