import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x493 198 0xf01001100000100000100000100200300000100200000100200300400500600700000000100200300400500600700800900a00000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 3632
#last_grid gridRef16x493 runRef16x493

namespace Ref16x493
def rule := Lift.literal 197 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 174, 175, 183, 186, 190, 192, 194]
def split : Second.Split 14 := ⟨9,6,1,2,6,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf01001100000100000100000100200300000100200000100200300400500600700000000100200300400500600700800900a00000000100200000000000100000000100000100200300000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 174, 175, 183, 186, 190, 192, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=197) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 174, 175, 183, 186, 190, 192, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 3632 (start 11) gridRef16x493 := runRef16x493

theorem grid : Lift.gate 198 21 11 frame split 45582
    (Carrier.stop 198 schedule gridRef16x493) = true := by decide +kernel

theorem entered : Lift.Entry rule 45582 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,36,40⟩ 197 11 45582
    (Carrier.stop 198 schedule gridRef16x493) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45582 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45582 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 152, 154, 155, 157, 158, 159, 162, 163, 174, 175, 183, 186, 190, 192, 194]

theorem transferred : RawEntry witness split 45582 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45582 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45582 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=45582) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45582+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=45582) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 197 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45582 frame ∧
      Highway (fun i => orbit v (45582+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=197) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x493
