import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x645 199 0xf01001101200000000100200300000000100000000100200300400500600000000000000100000100200300400000000100200300400000000100200300000000100200000000100000100000000000000000100000000000100000000000000100200000100000100000000100200300400500600700000000000000100200300400000100000000100000000000100200300400500600000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 3947
#last_grid gridRef16x645 runRef16x645

namespace Ref16x645
def rule := Lift.literal 198 [14, 30, 46, 62, 78, 94, 95, 96, 97, 104, 105, 106, 108, 109, 111, 116, 117, 118, 119, 127, 128, 130, 132, 135, 136, 137, 138, 140, 141, 142, 144, 145, 146, 147, 148, 150, 152, 153, 156, 157, 161, 162, 167, 168, 173, 175, 176, 177, 178, 185, 186, 188, 189, 193, 194]
def split : Second.Split 14 := ⟨3,4,0,8,8,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xf01001101200000000100200300000000100000000100200300400500600000000000000100000100200300400000000100200300400000000100200300000000100200000000100000100000000000000000100000000000100000000000000100200000100000100000000100200300400500600700000000000000100200300400000100000000100000000000100200300400500600000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 104, 105, 106, 108, 109, 111, 116, 117, 118, 119, 127, 128, 130, 132, 135, 136, 137, 138, 140, 141, 142, 144, 145, 146, 147, 148, 150, 152, 153, 156, 157, 161, 162, 167, 168, 173, 175, 176, 177, 178, 185, 186, 188, 189, 193, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=198) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 104, 105, 106, 108, 109, 111, 116, 117, 118, 119, 127, 128, 130, 132, 135, 136, 137, 138, 140, 141, 142, 144, 145, 146, 147, 148, 150, 152, 153, 156, 157, 161, 162, 167, 168, 173, 175, 176, 177, 178, 185, 186, 188, 189, 193, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 3947 (start 17) gridRef16x645 := runRef16x645

theorem grid : Lift.gate 199 16 17 frame split 46495
    (Carrier.stop 199 schedule gridRef16x645) = true := by decide +kernel

theorem entered : Lift.Entry rule 46495 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,33,35⟩ 198 17 46495
    (Carrier.stop 199 schedule gridRef16x645) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46495 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46495 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [14, 30, 46, 62, 78, 94, 95, 96, 97, 104, 105, 106, 108, 109, 111, 116, 117, 118, 119, 127, 128, 130, 132, 135, 136, 137, 138, 140, 141, 142, 144, 145, 146, 147, 148, 150, 152, 153, 156, 157, 161, 162, 167, 168, 173, 175, 176, 177, 178, 185, 186, 188, 189, 193, 194]

theorem transferred : RawEntry witness split 46495 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46495 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46495 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=46495) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46495+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=46495) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 198 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46495 frame ∧
      Highway (fun i => orbit v (46495+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=198) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x645
