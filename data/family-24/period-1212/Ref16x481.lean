import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x481 201 0xf01001101201301401501601701801901a01b01c01d01e01f00000100000000100000000100200000100200300000100000100000000100000000000000000100200300000000100200300000100200300000000000100200000100200300400000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 36 "" 16384 8337
#last_grid gridRef16x481 runRef16x481

namespace Ref16x481
def rule := Lift.literal 200 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 146, 150, 154, 155, 159, 160, 161, 162, 163, 165, 166, 168, 170, 174, 177, 178, 180, 181, 183]
def split : Second.Split 14 := ⟨2,6,1,9,6,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-9),.south⟩
def schedule := 0xf01001101201301401501601701801901a01b01c01d01e01f00000100000000100000000100200000100200300000100000100000000100000000000000000100200300000000100200300000100200300000000000100200000100200300400000000100200300000100000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 146, 150, 154, 155, 159, 160, 161, 162, 163, 165, 166, 168, 170, 174, 177, 178, 180, 181, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=200) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 146, 150, 154, 155, 159, 160, 161, 162, 163, 165, 166, 168, 170, 174, 177, 178, 180, 181, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 8337 (start 36) gridRef16x481 := runRef16x481

theorem grid : Lift.gate 201 19 36 frame split 72875
    (Carrier.stop 201 schedule gridRef16x481) = true := by decide +kernel

theorem entered : Lift.Entry rule 72875 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-32,-16,54,36⟩ 200 36 72875
    (Carrier.stop 201 schedule gridRef16x481) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72875 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72875 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 185 [14, 30, 46, 62, 78, 93, 94, 97, 99, 101, 102, 104, 105, 108, 109, 110, 112, 113, 114, 115, 116, 117, 118, 120, 121, 122, 127, 128, 129, 131, 135, 136, 141, 144, 145, 146, 150, 154, 155, 159, 160, 161, 162, 163, 165, 166, 168, 170, 174, 177, 178, 180, 181, 183]

theorem transferred : RawEntry witness split 72875 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72875 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72875 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=72875) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72875+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=72875) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72875 frame ∧
      Highway (fun i => orbit v (72875+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x481
