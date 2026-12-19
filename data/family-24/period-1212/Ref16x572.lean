import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x572 245 0xf01000000000000000100200000100000100200300000100000000100000000000000100000100000100000100000000000000100200000000100200300000100200300000000100200300400500000000100000000000000000100000000000100000000000000100000000000100200000000100200000100000000100200000000000100000100000100000100000100200300400500000100200300000000000100200000100200000100200000100200300400000000100200000100000000100200300000000100200300000100200300000100200300000100000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 20803
#last_grid gridRef16x572 runRef16x572

namespace Ref16x572
def rule := Lift.literal 244 [14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 181, 182, 183, 185, 186, 187, 188, 189, 191, 192, 198, 199, 203, 207, 208, 211, 212, 213, 214, 216, 218, 220, 222, 223, 224, 225, 227, 228, 230, 234, 236, 239, 240, 241, 242]
def split : Second.Split 14 := ⟨2,12,2,9,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(28,16),.east⟩
def schedule := 0xf01000000000000000100200000100000100200300000100000000100000000000000100000100000100000100000000000000100200000000100200300000100200300000000100200300400500000000100000000000000000100000000000100000000000000100000000000100200000000100200000100000000100200000000000100000100000100000100000100200300400500000100200300000000000100200000100200000100200000100200300400000000100200000100000000100200300000000100200300000100200300000100200300000100000000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 181, 182, 183, 185, 186, 187, 188, 189, 191, 192, 198, 199, 203, 207, 208, 211, 212, 213, 214, 216, 218, 220, 222, 223, 224, 225, 227, 228, 230, 234, 236, 239, 240, 241, 242]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=244) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 181, 182, 183, 185, 186, 187, 188, 189, 191, 192, 198, 199, 203, 207, 208, 211, 212, 213, 214, 216, 218, 220, 222, 223, 224, 225, 227, 228, 230, 234, 236, 239, 240, 241, 242]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 20803 (start 24) gridRef16x572 := runRef16x572

theorem grid : Lift.gate 245 43 24 frame split 141668
    (Carrier.stop 245 schedule gridRef16x572) = true := by decide +kernel

theorem entered : Lift.Entry rule 141668 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-15,50,48⟩ 244 24 141668
    (Carrier.stop 245 schedule gridRef16x572) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 141668 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 141668 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 242 [14, 30, 46, 62, 78, 93, 94, 96, 97, 99, 103, 107, 111, 112, 116, 117, 119, 122, 123, 128, 131, 134, 137, 138, 139, 143, 149, 151, 153, 155, 157, 158, 159, 162, 163, 165, 168, 169, 172, 173, 174, 176, 177, 178, 179, 181, 182, 183, 185, 186, 187, 188, 189, 191, 192, 198, 199, 203, 207, 208, 211, 212, 213, 214, 216, 218, 220, 222, 223, 224, 225, 227, 228, 230, 234, 236, 239, 240, 241, 242]

theorem transferred : RawEntry witness split 141668 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 141668 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 141668 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=141668) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (141668+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=141668) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 141668 frame ∧
      Highway (fun i => orbit v (141668+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x572
