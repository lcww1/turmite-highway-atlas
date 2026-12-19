import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x325 188 0xd00000100200000100200300400000100000000000100000000100000000000100200300000000000000100200000000100000100000000100200300000100000000100000000100200300000000100200000000100200300000100200000100000100200300400000000100200300400500000000100000000100200300000100200000100200300400000000100200300000100200000100000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 18 "" 16384 4149
#last_grid gridRef14x325 runRef14x325

namespace Ref14x325
def rule := Lift.literal 187 [12, 26, 40, 54, 68, 83, 85, 87, 90, 94, 95, 100, 103, 107, 108, 110, 111, 117, 118, 123, 125, 128, 132, 133, 136, 137, 141, 142, 144, 145, 147, 151, 152, 154, 156, 157, 160, 161, 162, 163, 167, 168, 169, 171, 172, 174, 175, 176, 178, 183, 186]
def split : Second.Split 12 := ⟨2,3,0,7,7,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(5,22),.north⟩
def schedule := 0xd00000100200000100200300400000100000000000100000000100000000000100200300000000000000100200000000100000100000000100200300000100000000100000000100200300000000100200000000100200300000100200000100000100200300400000000100200300400500000000100000000100200300000100200000100200300400000000100200300000100200000100000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[12, 26, 40, 54, 68, 83, 85, 87, 90, 94, 95, 100, 103, 107, 108, 110, 111, 117, 118, 123, 125, 128, 132, 133, 136, 137, 141, 142, 144, 145, 147, 151, 152, 154, 156, 157, 160, 161, 162, 163, 167, 168, 169, 171, 172, 174, 175, 176, 178, 183, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=187) (rs:=[12, 26, 40, 54, 68, 83, 85, 87, 90, 94, 95, 100, 103, 107, 108, 110, 111, 117, 118, 123, 125, 128, 132, 133, 136, 137, 141, 142, 144, 145, 147, 151, 152, 154, 156, 157, 160, 161, 162, 163, 167, 168, 169, 171, 172, 174, 175, 176, 178, 183, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 4149 (start 18) gridRef14x325 := runRef14x325

theorem grid : Lift.gate 188 13 18 frame split 42265
    (Carrier.stop 188 schedule gridRef14x325) = true := by decide +kernel

theorem entered : Lift.Entry rule 42265 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-14,32,38⟩ 187 18 42265
    (Carrier.stop 188 schedule gridRef14x325) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42265 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42265 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [12, 26, 40, 54, 68, 83, 85, 87, 90, 94, 95, 100, 103, 107, 108, 110, 111, 117, 118, 123, 125, 128, 132, 133, 136, 137, 141, 142, 144, 145, 147, 151, 152, 154, 156, 157, 160, 161, 162, 163, 167, 168, 169, 171, 172, 174, 175, 176, 178, 183, 186]

theorem transferred : RawEntry witness split 42265 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42265 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42265 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=42265) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42265+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=42265) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 187 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42265 frame ∧
      Highway (fun i => orbit v (42265+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=187) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x325
