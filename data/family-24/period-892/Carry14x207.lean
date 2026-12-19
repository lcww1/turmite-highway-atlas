import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runCarry14x207 189 0xd00e00f01001101201300000000100200000000100000000100000100200300000000000000100200300400500000100000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00000000100000000000100200300000000100000000000000000100200000000100000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 36 "" 16384 10452
#last_grid gridCarry14x207 runCarry14x207

namespace Carry14x207
def rule := Lift.literal 188 [12, 26, 40, 54, 68, 83, 86, 88, 89, 92, 93, 94, 95, 96, 98, 99, 103, 104, 105, 107, 108, 122, 134, 146, 147, 148, 151, 152, 153, 156, 158, 164, 165, 166, 167, 171, 173, 174, 176, 177, 180, 181]
def split : Second.Split 12 := ⟨1,10,11,8,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-27),.east⟩
def schedule := 0xd00e00f01001101201300000000100200000000100000000100000100200300000000000000100200300400500000100000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00d00000000100000000000100200300000000100000000000000000100200000000100000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[12, 26, 40, 54, 68, 83, 86, 88, 89, 92, 93, 94, 95, 96, 98, 99, 103, 104, 105, 107, 108, 122, 134, 146, 147, 148, 151, 152, 153, 156, 158, 164, 165, 166, 167, 171, 173, 174, 176, 177, 180, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=188) (rs:=[12, 26, 40, 54, 68, 83, 86, 88, 89, 92, 93, 94, 95, 96, 98, 99, 103, 104, 105, 107, 108, 122, 134, 146, 147, 148, 151, 152, 153, 156, 158, 164, 165, 166, 167, 171, 173, 174, 176, 177, 180, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 10452 (start 36) gridCarry14x207 := runCarry14x207

theorem grid : Lift.gate 189 15 36 frame split 99166
    (Carrier.stop 189 schedule gridCarry14x207) = true := by decide +kernel

theorem entered : Lift.Entry rule 99166 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-32,-30,51,54⟩ 188 36 99166
    (Carrier.stop 189 schedule gridCarry14x207) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 99166 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 99166 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [12, 26, 40, 54, 68, 83, 86, 88, 89, 92, 93, 94, 95, 96, 98, 99, 103, 104, 105, 107, 108, 122, 134, 146, 147, 148, 151, 152, 153, 156, 158, 164, 165, 166, 167, 171, 173, 174, 176, 177, 180, 181]

theorem transferred : RawEntry witness split 99166 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 99166 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 99166 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=99166) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (99166+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=99166) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 99166 frame ∧
      Highway (fun i => orbit v (99166+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Carry14x207
