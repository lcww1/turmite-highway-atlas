import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x315 219 0xf01000000000000000100200000000000000000100200300400500600000000100000100200300000000100200000000100000000000000000000000100200300000000000100200000000100000000100200000000100200000100200300000000000100000000100200000000000000000100000000100200300400000100000000100000000100200000000000100200300000100200300000000000000000000000000100200000000000100200300400000000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 22 "" 16384 15583
#last_grid gridRef16x315 runRef16x315

namespace Ref16x315
def rule := Lift.literal 218 [14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 120, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 143, 144, 145, 146, 147, 150, 151, 153, 154, 155, 159, 162, 163, 166, 167, 169, 170, 173, 174, 175, 179, 180, 181, 182, 183, 184, 185, 187, 188, 191, 192, 196, 198, 199, 206, 207, 208, 209, 210, 213, 214, 215, 216]
def split : Second.Split 14 := ⟨1,8,0,10,4,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,31),.west⟩
def schedule := 0xf01000000000000000100200000000000000000100200300400500600000000100000100200300000000100200000000100000000000000000000000100200300000000000100200000000100000000100200000000100200000100200300000000000100000000100200000000000000000100000000100200300400000100000000100000000100200000000000100200300000100200300000000000000000000000000100200000000000100200300400000000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 120, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 143, 144, 145, 146, 147, 150, 151, 153, 154, 155, 159, 162, 163, 166, 167, 169, 170, 173, 174, 175, 179, 180, 181, 182, 183, 184, 185, 187, 188, 191, 192, 196, 198, 199, 206, 207, 208, 209, 210, 213, 214, 215, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=218) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 120, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 143, 144, 145, 146, 147, 150, 151, 153, 154, 155, 159, 162, 163, 166, 167, 169, 170, 173, 174, 175, 179, 180, 181, 182, 183, 184, 185, 187, 188, 191, 192, 196, 198, 199, 206, 207, 208, 209, 210, 213, 214, 215, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 15583 (start 22) gridRef16x315 := runRef16x315

theorem grid : Lift.gate 219 21 22 frame split 104838
    (Carrier.stop 219 schedule gridRef16x315) = true := by decide +kernel

theorem entered : Lift.Entry rule 104838 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-11,43,52⟩ 218 22 104838
    (Carrier.stop 219 schedule gridRef16x315) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104838 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104838 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 120, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 143, 144, 145, 146, 147, 150, 151, 153, 154, 155, 159, 162, 163, 166, 167, 169, 170, 173, 174, 175, 179, 180, 181, 182, 183, 184, 185, 187, 188, 191, 192, 196, 198, 199, 206, 207, 208, 209, 210, 213, 214, 215, 216]

theorem transferred : RawEntry witness split 104838 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104838 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104838 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=104838) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104838+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=104838) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 104838 frame ∧
      Highway (fun i => orbit v (104838+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x315
