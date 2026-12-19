import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x1035 160 0xf00000000000100000000100200300400500000100000100000100000000000100000100000100000100200300000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 11 "" 16384 2503
#last_grid gridRef16x1035 runRef16x1035

namespace Ref16x1035
def rule := Lift.literal 159 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 133, 135, 137, 139, 140, 141, 143, 145, 147, 153, 154, 156, 157, 158]
def split : Second.Split 14 := ⟨6,8,14,5,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xf00000000000100000000100200300400500000100000100000100000000000100000100000100000100200300000100000100200000000000000000100200300000000000000000000000000000100200300000100200000100200300000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 133, 135, 137, 139, 140, 141, 143, 145, 147, 153, 154, 156, 157, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=159) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 133, 135, 137, 139, 140, 141, 143, 145, 147, 153, 154, 156, 157, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 2503 (start 11) gridRef16x1035 := runRef16x1035

theorem grid : Lift.gate 160 13 11 frame split 27971
    (Carrier.stop 160 schedule gridRef16x1035) = true := by decide +kernel

theorem entered : Lift.Entry rule 27971 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,27,32⟩ 159 11 27971
    (Carrier.stop 160 schedule gridRef16x1035) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27971 ≤ 159 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27971 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 158 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 101, 104, 108, 109, 110, 111, 112, 113, 114, 115, 116, 120, 121, 122, 123, 124, 127, 129, 133, 135, 137, 139, 140, 141, 143, 145, 147, 153, 154, 156, 157, 158]

theorem transferred : RawEntry witness split 27971 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27971 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27971 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=27971) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27971+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=27971) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 159 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27971 frame ∧
      Highway (fun i => orbit v (27971+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=159) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x1035
