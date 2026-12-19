import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x739 243 0xf01001100000000000000100000100200000100000000000100000000100200300400000100200000000000100200300000000000000100200000000000100200000000000100000100200000100000100000000100200300000000000100000100000100000100200000100000100200000000000000000100200300400500600700000100200000000100000000100200300000000000100200000000000100200000000100200300400500600000000100200000000000000000100200300000100200000000000000100200000000000000000000100000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 26 "" 16384 16805
#last_grid gridRef16x739 runRef16x739

namespace Ref16x739
def rule := Lift.literal 242 [14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 187, 188, 190, 192, 195, 197, 198, 199, 202, 203, 204, 207, 208, 209, 210, 214, 215, 216, 219, 224, 225, 227, 228, 229, 231, 234, 236, 237, 238, 239]
def split : Second.Split 14 := ⟨3,10,4,8,2,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-16),.east⟩
def schedule := 0xf01001100000000000000100000100200000100000000000100000000100200300400000100200000000000100200300000000000000100200000000000100200000000000100000100200000100000100000000100200300000000000100000100000100000100200000100000100200000000000000000100200300400500600700000100200000000100000000100200300000000000100200000000000100200000000100200300400500600000000100200000000000000000100200300000100200000000000000100200000000000000000000100000100200300400500600700800900a00b00c00d00e00f01001101201300000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 187, 188, 190, 192, 195, 197, 198, 199, 202, 203, 204, 207, 208, 209, 210, 214, 215, 216, 219, 224, 225, 227, 228, 229, 231, 234, 236, 237, 238, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=242) (rs:=[14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 187, 188, 190, 192, 195, 197, 198, 199, 202, 203, 204, 207, 208, 209, 210, 214, 215, 216, 219, 224, 225, 227, 228, 229, 231, 234, 236, 237, 238, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 16805 (start 26) gridRef16x739 := runRef16x739

theorem grid : Lift.gate 243 16 26 frame split 122356
    (Carrier.stop 243 schedule gridRef16x739) = true := by decide +kernel

theorem entered : Lift.Entry rule 122356 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-20,46,49⟩ 242 26 122356
    (Carrier.stop 243 schedule gridRef16x739) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 122356 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 122356 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [14, 30, 46, 62, 78, 98, 100, 101, 102, 103, 104, 105, 108, 109, 110, 111, 114, 118, 119, 120, 121, 122, 125, 126, 133, 134, 137, 138, 139, 142, 143, 144, 148, 149, 151, 152, 155, 163, 164, 165, 166, 167, 170, 172, 175, 177, 179, 181, 182, 183, 187, 188, 190, 192, 195, 197, 198, 199, 202, 203, 204, 207, 208, 209, 210, 214, 215, 216, 219, 224, 225, 227, 228, 229, 231, 234, 236, 237, 238, 239]

theorem transferred : RawEntry witness split 122356 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 122356 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 122356 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=122356) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (122356+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=122356) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 122356 frame ∧
      Highway (fun i => orbit v (122356+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x739
