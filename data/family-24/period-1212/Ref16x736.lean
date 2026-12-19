import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x736 228 0xf00000100000000100000000000100000100000000000000100000000000100000100000000100200000000000100200300000100200300400000000000000000000100200000000000000000000100000100000100200000100200300000000100200000100000100200000100000100000000000100200300400000000100000000000000100200300400500600000000000100000100200300400000100200000000000000100000000100200000000100000000000000100200300400500600000100200300000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 33 "" 16384 13351
#last_grid gridRef16x736 runRef16x736

namespace Ref16x736
def rule := Lift.literal 227 [14, 30, 46, 62, 78, 94, 98, 105, 106, 107, 108, 110, 111, 114, 115, 117, 118, 119, 120, 123, 128, 130, 131, 132, 139, 140, 141, 142, 144, 145, 150, 151, 152, 154, 156, 159, 161, 164, 165, 169, 172, 174, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 194, 198, 199, 200, 203, 204, 206, 208, 209, 210, 212, 213, 214, 215, 217, 219, 220, 221, 223, 224, 226]
def split : Second.Split 14 := ⟨3,10,1,8,2,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-34),.east⟩
def schedule := 0xf00000100000000100000000000100000100000000000000100000000000100000100000000100200000000000100200300000100200300400000000000000000000100200000000000000000000100000100000100200000100200300000000100200000100000100200000100000100000000000100200300400000000100000000000000100200300400500600000000000100000100200300400000100200000000000000100000000100200000000100000000000000100200300400500600000100200300000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[14, 30, 46, 62, 78, 94, 98, 105, 106, 107, 108, 110, 111, 114, 115, 117, 118, 119, 120, 123, 128, 130, 131, 132, 139, 140, 141, 142, 144, 145, 150, 151, 152, 154, 156, 159, 161, 164, 165, 169, 172, 174, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 194, 198, 199, 200, 203, 204, 206, 208, 209, 210, 212, 213, 214, 215, 217, 219, 220, 221, 223, 224, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=227) (rs:=[14, 30, 46, 62, 78, 94, 98, 105, 106, 107, 108, 110, 111, 114, 115, 117, 118, 119, 120, 123, 128, 130, 131, 132, 139, 140, 141, 142, 144, 145, 150, 151, 152, 154, 156, 159, 161, 164, 165, 169, 172, 174, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 194, 198, 199, 200, 203, 204, 206, 208, 209, 210, 212, 213, 214, 215, 217, 219, 220, 221, 223, 224, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 13351 (start 33) gridRef16x736 := runRef16x736

theorem grid : Lift.gate 228 15 33 frame split 134204
    (Carrier.stop 228 schedule gridRef16x736) = true := by decide +kernel

theorem entered : Lift.Entry rule 134204 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-37,54,58⟩ 227 33 134204
    (Carrier.stop 228 schedule gridRef16x736) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 134204 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 134204 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [14, 30, 46, 62, 78, 94, 98, 105, 106, 107, 108, 110, 111, 114, 115, 117, 118, 119, 120, 123, 128, 130, 131, 132, 139, 140, 141, 142, 144, 145, 150, 151, 152, 154, 156, 159, 161, 164, 165, 169, 172, 174, 176, 177, 178, 179, 180, 181, 184, 185, 186, 187, 188, 189, 194, 198, 199, 200, 203, 204, 206, 208, 209, 210, 212, 213, 214, 215, 217, 219, 220, 221, 223, 224, 226]

theorem transferred : RawEntry witness split 134204 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 134204 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 134204 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=134204) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (134204+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=134204) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 134204 frame ∧
      Highway (fun i => orbit v (134204+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x736
