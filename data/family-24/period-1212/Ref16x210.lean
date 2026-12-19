import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x210 157 0xf00000100200000100000000100000000100200300000000100000100200000100200300400500600000100000000100200300400000000100000100000100200300400000000100000000100000000100000100000100200300000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 4801
#last_grid gridRef16x210 runRef16x210

namespace Ref16x210
def rule := Lift.literal 156 [14, 30, 46, 62, 78, 93, 96, 100, 102, 104, 105, 107, 108, 110, 111, 116, 118, 120, 121, 126, 127, 129, 136, 139, 141, 142, 146, 147, 149, 150, 152, 155]
def split : Second.Split 14 := ⟨10,11,14,1,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-13),.south⟩
def schedule := 0xf00000100200000100000000100000000100200300000000100000100200000100200300400500600000100000000100200300400000000100000100000100200300400000000100000000100000000100000100000100200300000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[14, 30, 46, 62, 78, 93, 96, 100, 102, 104, 105, 107, 108, 110, 111, 116, 118, 120, 121, 126, 127, 129, 136, 139, 141, 142, 146, 147, 149, 150, 152, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=156) (rs:=[14, 30, 46, 62, 78, 93, 96, 100, 102, 104, 105, 107, 108, 110, 111, 116, 118, 120, 121, 126, 127, 129, 136, 139, 141, 142, 146, 147, 149, 150, 152, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 4801 (start 24) gridRef16x210 := runRef16x210

theorem grid : Lift.gate 157 16 24 frame split 58263
    (Carrier.stop 157 schedule gridRef16x210) = true := by decide +kernel

theorem entered : Lift.Entry rule 58263 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-17,36,36⟩ 156 24 58263
    (Carrier.stop 157 schedule gridRef16x210) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58263 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58263 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [14, 30, 46, 62, 78, 93, 96, 100, 102, 104, 105, 107, 108, 110, 111, 116, 118, 120, 121, 126, 127, 129, 136, 139, 141, 142, 146, 147, 149, 150, 152, 155]

theorem transferred : RawEntry witness split 58263 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58263 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58263 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=58263) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58263+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=58263) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58263 frame ∧
      Highway (fun i => orbit v (58263+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x210
