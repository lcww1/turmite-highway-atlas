import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x733 161 0xf00000100000100200000000100000100200000100000100200300400000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 4379
#last_grid gridRef16x733 runRef16x733

namespace Ref16x733
def rule := Lift.literal 160 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 146, 148, 151, 153, 154, 157, 159]
def split : Second.Split 14 := ⟨8,3,1,3,9,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xf00000100000100200000000100000100200000100000100200300400000000100200000100000000000000000000100200000000000000100000000000000000100000100200000100000100200300000000100200000100000000100000100200300000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 146, 148, 151, 153, 154, 157, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=160) (rs:=[14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 146, 148, 151, 153, 154, 157, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 4379 (start 25) gridRef16x733 := runRef16x733

theorem grid : Lift.gate 161 13 25 frame split 45707
    (Carrier.stop 161 schedule gridRef16x733) = true := by decide +kernel

theorem entered : Lift.Entry rule 45707 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-12,38,33⟩ 160 25 45707
    (Carrier.stop 161 schedule gridRef16x733) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45707 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45707 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [14, 30, 46, 62, 78, 93, 94, 98, 100, 101, 103, 106, 107, 111, 113, 116, 118, 119, 120, 121, 122, 124, 125, 126, 127, 130, 131, 132, 133, 134, 135, 137, 140, 141, 146, 148, 151, 153, 154, 157, 159]

theorem transferred : RawEntry witness split 45707 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45707 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45707 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=45707) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45707+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=45707) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45707 frame ∧
      Highway (fun i => orbit v (45707+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x733
