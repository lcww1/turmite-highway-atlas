import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x751 243 0xf01001101201300000100000100200000100200300400500000100000000000100200300400000100200300400000000100000000100000000100000100200000000100000100200000000100200300000100200000100200300000000100000100200300000100000100200300000100200000000000000000100000000100200000000100000000100000100000100200000000100200300400000100200000000100200000100200000000000000100200300000000100200300000100200000000100000100000000100000100200300000000100200300400500600000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 29 "" 16384 19967
#last_grid gridRef16x751 runRef16x751

namespace Ref16x751
def rule := Lift.literal 242 [14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 182, 186, 189, 193, 194, 197, 199, 200, 203, 205, 206, 208, 209, 211, 212, 217, 222, 223, 224, 226, 232, 235, 237]
def split : Second.Split 14 := ⟨3,11,1,8,1,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,32),.north⟩
def schedule := 0xf01001101201300000100000100200000100200300400500000100000000000100200300400000100200300400000000100000000100000000100000100200000000100000100200000000100200300000100200000100200300000000100000100200300000100000100200300000100200000000000000000100000000100200000000100000000100000100000100200000000100200300400000100200000000100200000100200000000000000100200300000000100200300000100200000000100000100000000100000100200300000000100200300400500600000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 182, 186, 189, 193, 194, 197, 199, 200, 203, 205, 206, 208, 209, 211, 212, 217, 222, 223, 224, 226, 232, 235, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=242) (rs:=[14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 182, 186, 189, 193, 194, 197, 199, 200, 203, 205, 206, 208, 209, 211, 212, 217, 222, 223, 224, 226, 232, 235, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 19967 (start 29) gridRef16x751 := runRef16x751

theorem grid : Lift.gate 243 13 29 frame split 153073
    (Carrier.stop 243 schedule gridRef16x751) = true := by decide +kernel

theorem entered : Lift.Entry rule 153073 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-16,60,50⟩ 242 29 153073
    (Carrier.stop 243 schedule gridRef16x751) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 153073 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 153073 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [14, 30, 46, 62, 78, 94, 101, 102, 106, 108, 109, 111, 113, 114, 117, 121, 122, 126, 127, 128, 129, 132, 135, 136, 139, 144, 145, 148, 150, 152, 153, 155, 156, 159, 160, 162, 163, 164, 165, 166, 169, 173, 175, 179, 181, 182, 186, 189, 193, 194, 197, 199, 200, 203, 205, 206, 208, 209, 211, 212, 217, 222, 223, 224, 226, 232, 235, 237]

theorem transferred : RawEntry witness split 153073 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 153073 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 153073 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=153073) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (153073+i)) 1212 (2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=153073) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 153073 frame ∧
      Highway (fun i => orbit v (153073+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x751
