import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x314 222 0xf00000000100000000000100200000000100000000000100200300400500600000000100200300400000000000000000100200300000100200000000100000100200300000100000000100000000000100200000100200000100000100200000000000000000100200000000000000000100000000100000100200000000100200300000100200300000000100000000100200300400500600000000100000000100200000000100200000000100000000100200300400000000000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 33 "" 16384 7173
#last_grid gridRef16x314 runRef16x314

namespace Ref16x314
def rule := Lift.literal 221 [14, 30, 46, 62, 78, 94, 95, 97, 98, 99, 104, 105, 107, 108, 111, 112, 115, 116, 118, 119, 126, 127, 129, 130, 134, 138, 139, 142, 144, 145, 147, 148, 149, 150, 151, 154, 155, 156, 157, 158, 161, 163, 166, 169, 170, 171, 173, 174, 176, 180, 182, 183, 186, 190, 191, 192, 193, 194, 199, 200, 207, 208, 209, 211, 212, 215, 216, 217, 219, 220]
def split : Second.Split 14 := ⟨10,5,0,1,7,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-26,-13),.south⟩
def schedule := 0xf00000000100000000000100200000000100000000000100200300400500600000000100200300400000000000000000100200300000100200000000100000100200300000100000000100000000000100200000100200000100000100200000000000000000100200000000000000000100000000100000100200000000100200300000100200300000000100000000100200300400500600000000100000000100200000000100200000000100000000100200300400000000000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[14, 30, 46, 62, 78, 94, 95, 97, 98, 99, 104, 105, 107, 108, 111, 112, 115, 116, 118, 119, 126, 127, 129, 130, 134, 138, 139, 142, 144, 145, 147, 148, 149, 150, 151, 154, 155, 156, 157, 158, 161, 163, 166, 169, 170, 171, 173, 174, 176, 180, 182, 183, 186, 190, 191, 192, 193, 194, 199, 200, 207, 208, 209, 211, 212, 215, 216, 217, 219, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=221) (rs:=[14, 30, 46, 62, 78, 94, 95, 97, 98, 99, 104, 105, 107, 108, 111, 112, 115, 116, 118, 119, 126, 127, 129, 130, 134, 138, 139, 142, 144, 145, 147, 148, 149, 150, 151, 154, 155, 156, 157, 158, 161, 163, 166, 169, 170, 171, 173, 174, 176, 180, 182, 183, 186, 190, 191, 192, 193, 194, 199, 200, 207, 208, 209, 211, 212, 215, 216, 217, 219, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 7173 (start 33) gridRef16x314 := runRef16x314

theorem grid : Lift.gate 222 21 33 frame split 69595
    (Carrier.stop 222 schedule gridRef16x314) = true := by decide +kernel

theorem entered : Lift.Entry rule 69595 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-22,44,40⟩ 221 33 69595
    (Carrier.stop 222 schedule gridRef16x314) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69595 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69595 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [14, 30, 46, 62, 78, 94, 95, 97, 98, 99, 104, 105, 107, 108, 111, 112, 115, 116, 118, 119, 126, 127, 129, 130, 134, 138, 139, 142, 144, 145, 147, 148, 149, 150, 151, 154, 155, 156, 157, 158, 161, 163, 166, 169, 170, 171, 173, 174, 176, 180, 182, 183, 186, 190, 191, 192, 193, 194, 199, 200, 207, 208, 209, 211, 212, 215, 216, 217, 219, 220]

theorem transferred : RawEntry witness split 69595 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69595 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69595 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=69595) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69595+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=69595) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69595 frame ∧
      Highway (fun i => orbit v (69595+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x314
