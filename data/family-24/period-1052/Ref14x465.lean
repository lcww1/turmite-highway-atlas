import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x465 219 0xd00000100000100000100200300000100200000000000000100000100000000100200300400500600000000000000000000100000100200300000100200300000000000100000100200000000000000000100200300000000000000000100000100200000100200000000100200000000100200300400000000100000000000100200000100200000000000100000100200300000100200300400000100000100000000100000100000000100200300400000100000000100200300000100200000100200000000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 9989
#last_grid gridRef14x465 runRef14x465

namespace Ref14x465
def rule := Lift.literal 218 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 87, 90, 93, 97, 98, 100, 105, 106, 108, 110, 111, 113, 115, 120, 124, 126, 127, 128, 131, 134, 135, 136, 138, 139, 144, 145, 148, 149, 152, 155, 157, 158, 159, 160, 161, 165, 166, 167, 168, 169, 172, 174, 175, 176, 180, 184, 186, 187, 188, 189, 190, 191, 198, 199, 201, 203, 204, 205, 206, 209, 213, 215, 217]
def split : Second.Split 12 := ⟨3,2,10,6,8,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,19),.west⟩
def schedule := 0xd00000100000100000100200300000100200000000000000100000100000000100200300400500600000000000000000000100000100200300000100200300000000000100000100200000000000000000100200300000000000000000100000100200000100200000000100200000000100200300400000000100000000000100200000100200000000000100000100200300000100200300400000100000100000000100000100000000100200300400000100000000100200300000100200000100200000000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 87, 90, 93, 97, 98, 100, 105, 106, 108, 110, 111, 113, 115, 120, 124, 126, 127, 128, 131, 134, 135, 136, 138, 139, 144, 145, 148, 149, 152, 155, 157, 158, 159, 160, 161, 165, 166, 167, 168, 169, 172, 174, 175, 176, 180, 184, 186, 187, 188, 189, 190, 191, 198, 199, 201, 203, 204, 205, 206, 209, 213, 215, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=218) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 87, 90, 93, 97, 98, 100, 105, 106, 108, 110, 111, 113, 115, 120, 124, 126, 127, 128, 131, 134, 135, 136, 138, 139, 144, 145, 148, 149, 152, 155, 157, 158, 159, 160, 161, 165, 166, 167, 168, 169, 172, 174, 175, 176, 180, 184, 186, 187, 188, 189, 190, 191, 198, 199, 201, 203, 204, 205, 206, 209, 213, 215, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 9989 (start 22) gridRef14x465 := runRef14x465

theorem grid : Lift.gate 219 15 22 frame split 77170
    (Carrier.stop 219 schedule gridRef14x465) = true := by decide +kernel

theorem entered : Lift.Entry rule 77170 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-21,46,44⟩ 218 22 77170
    (Carrier.stop 219 schedule gridRef14x465) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 77170 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 77170 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 87, 90, 93, 97, 98, 100, 105, 106, 108, 110, 111, 113, 115, 120, 124, 126, 127, 128, 131, 134, 135, 136, 138, 139, 144, 145, 148, 149, 152, 155, 157, 158, 159, 160, 161, 165, 166, 167, 168, 169, 172, 174, 175, 176, 180, 184, 186, 187, 188, 189, 190, 191, 198, 199, 201, 203, 204, 205, 206, 209, 213, 215, 217]

theorem transferred : RawEntry witness split 77170 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 77170 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 77170 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=77170) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (77170+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=77170) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 77170 frame ∧
      Highway (fun i => orbit v (77170+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x465
