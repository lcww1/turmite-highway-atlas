import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x044 173 0xf01001101200000100000100200000100000000000100000000000100000100200000100200300400000100000100000100000100200000000100200300400000100000100200000100000000100000000100200300400500600700000100200000100200000000100000000100000100200000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 4677
#last_grid gridRef16x044 runRef16x044

namespace Ref16x044
def rule := Lift.literal 172 [14, 30, 46, 62, 78, 94, 95, 96, 99, 101, 102, 104, 105, 108, 111, 119, 120, 122, 123, 125, 128, 130, 135, 136, 139, 141, 143, 145, 150, 153, 155, 156, 157, 159, 160, 161, 163, 166, 168]
def split : Second.Split 14 := ⟨0,2,14,11,10,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,10),.east⟩
def schedule := 0xf01001101200000100000100200000100000000000100000000000100000100200000100200300400000100000100000100000100200000000100200300400000100000100200000100000000100000000100200300400500600700000100200000100200000000100000000100000100200000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 173 schedule :=
  Lift.checked (k:=172) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 99, 101, 102, 104, 105, 108, 111, 119, 120, 122, 123, 125, 128, 130, 135, 136, 139, 141, 143, 145, 150, 153, 155, 156, 157, 159, 160, 161, 163, 166, 168]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=172) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 99, 101, 102, 104, 105, 108, 111, 119, 120, 122, 123, 125, 128, 130, 135, 136, 139, 141, 143, 145, 150, 153, 155, 156, 157, 159, 160, 161, 163, 166, 168]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 173 schedule 4677 (start 25) gridRef16x044 := runRef16x044

theorem grid : Lift.gate 173 34 25 frame split 58132
    (Carrier.stop 173 schedule gridRef16x044) = true := by decide +kernel

theorem entered : Lift.Entry rule 58132 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-12,39,42⟩ 172 25 58132
    (Carrier.stop 173 schedule gridRef16x044) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58132 ≤ 172 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58132 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 168 [14, 30, 46, 62, 78, 94, 95, 96, 99, 101, 102, 104, 105, 108, 111, 119, 120, 122, 123, 125, 128, 130, 135, 136, 139, 141, 143, 145, 150, 153, 155, 156, 157, 159, 160, 161, 163, 166, 168]

theorem transferred : RawEntry witness split 58132 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58132 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58132 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=58132) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58132+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=58132) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 172 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58132 frame ∧
      Highway (fun i => orbit v (58132+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=172) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x044
