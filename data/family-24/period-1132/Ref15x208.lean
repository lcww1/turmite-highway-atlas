import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x208 227 0xe00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100000000100200300400000000100000000100200000100200300000000000000000100200000100200300000000000100000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 9392
#last_grid gridRef15x208 runRef15x208

namespace Ref15x208
def rule := Lift.literal 226 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 154, 157, 158, 159, 160, 161, 165, 168, 169, 171, 172, 177, 178, 180, 194, 209, 224]
def split : Second.Split 13 := ⟨9,9,1,1,2,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,-13),.east⟩
def schedule := 0xe00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100000000100200300400000000100000000100200000100200300000000000000000100200000100200300000000000100000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 227 schedule :=
  Lift.checked (k:=226) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 154, 157, 158, 159, 160, 161, 165, 168, 169, 171, 172, 177, 178, 180, 194, 209, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=226) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 154, 157, 158, 159, 160, 161, 165, 168, 169, 171, 172, 177, 178, 180, 194, 209, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 227 schedule 9392 (start 19) gridRef15x208 := runRef15x208

theorem grid : Lift.gate 227 20 19 frame split 83166
    (Carrier.stop 227 schedule gridRef15x208) = true := by decide +kernel

theorem entered : Lift.Entry rule 83166 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-21,42,45⟩ 226 19 83166
    (Carrier.stop 227 schedule gridRef15x208) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83166 ≤ 226 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83166 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 148, 149, 150, 154, 157, 158, 159, 160, 161, 165, 168, 169, 171, 172, 177, 178, 180]

theorem transferred : RawEntry witness split 83166 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83166 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83166 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=83166) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83166+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=83166) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 226 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83166 frame ∧
      Highway (fun i => orbit v (83166+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=226) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x208
