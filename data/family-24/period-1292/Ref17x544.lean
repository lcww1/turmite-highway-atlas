import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x544 166 0x1001100000000000100200000100000100000000100000100200000000000000000100000000100200000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 2800
#last_grid gridRef17x544 runRef17x544

namespace Ref17x544
def rule := Lift.literal 165 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 153, 154, 156, 158, 161, 162, 163]
def split : Second.Split 15 := ⟨10,7,15,2,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1001100000000000100200000100000100000000100000100200000000000000000100000000100200000000100200000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 153, 154, 156, 158, 161, 162, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=165) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 153, 154, 156, 158, 161, 162, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 2800 (start 23) gridRef17x544 := runRef17x544

theorem grid : Lift.gate 166 19 23 frame split 30261
    (Carrier.stop 166 schedule gridRef17x544) = true := by decide +kernel

theorem entered : Lift.Entry rule 30261 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-13,29,28⟩ 165 23 30261
    (Carrier.stop 166 schedule gridRef17x544) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30261 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30261 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 137, 138, 141, 142, 144, 145, 146, 147, 148, 151, 153, 154, 156, 158, 161, 162, 163]

theorem transferred : RawEntry witness split 30261 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30261 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30261 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=30261) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30261+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=30261) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30261 frame ∧
      Highway (fun i => orbit v (30261+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x544
