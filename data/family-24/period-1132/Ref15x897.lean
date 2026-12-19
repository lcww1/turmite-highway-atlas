import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x897 241 0xe00f00000100200300400500000000100000000100200300000100200000100000000000000100200300400000100200000100200000100200300000000100200000100000100000000100000100000100000100200000000100200000100200000100000100200000100000000100000000100000000100000100000000100000100000000100200300000000100000100200000000000000100200000100200300000000000100000000100200000000000000100000000100200000000100000000000100000000100000000100000100000000000100200000000000000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 15832
#last_grid gridRef15x897 runRef15x897

namespace Ref15x897
def rule := Lift.literal 240 [13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 182, 183, 186, 188, 190, 192, 193, 195, 197, 200, 201, 205, 208, 211, 216, 217, 218, 219, 221, 224, 228, 229, 231, 232, 238]
def split : Second.Split 13 := ⟨5,7,12,5,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-23),.east⟩
def schedule := 0xe00f00000100200300400500000000100000000100200300000100200000100000000000000100200300400000100200000100200000100200300000000100200000100000100000000100000100000100000100200000000100200000100200000100000100200000100000000100000000100000000100000100000000100000100000000100200300000000100000100200000000000000100200000100200300000000000100000000100200000000000000100000000100200000000100000000000100000000100000000100000100000000000100200000000000000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 182, 183, 186, 188, 190, 192, 193, 195, 197, 200, 201, 205, 208, 211, 216, 217, 218, 219, 221, 224, 228, 229, 231, 232, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=240) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 182, 183, 186, 188, 190, 192, 193, 195, 197, 200, 201, 205, 208, 211, 216, 217, 218, 219, 221, 224, 228, 229, 231, 232, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 15832 (start 22) gridRef15x897 := runRef15x897

theorem grid : Lift.gate 241 15 22 frame split 97354
    (Carrier.stop 241 schedule gridRef15x897) = true := by decide +kernel

theorem entered : Lift.Entry rule 97354 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-26,44,45⟩ 240 22 97354
    (Carrier.stop 241 schedule gridRef15x897) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 97354 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 97354 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 182, 183, 186, 188, 190, 192, 193, 195, 197, 200, 201, 205, 208, 211, 216, 217, 218, 219, 221, 224, 228, 229, 231, 232, 238]

theorem transferred : RawEntry witness split 97354 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 97354 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 97354 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=97354) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (97354+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=97354) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 97354 frame ∧
      Highway (fun i => orbit v (97354+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x897
