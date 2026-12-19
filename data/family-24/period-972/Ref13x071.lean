import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x071 150 0xc00d00e00f01001100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000100200000100000000000000100000100000100000100200000000100200300000000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 4447
#last_grid gridRef13x071 runRef13x071

namespace Ref13x071
def rule := Lift.literal 149 [11, 24, 37, 50, 63, 75, 78, 79, 80, 84, 85, 88, 90, 92, 94, 95, 96, 97, 99, 102, 103, 105, 117, 130, 143]
def split : Second.Split 11 := ⟨0,5,11,8,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,20),.north⟩
def schedule := 0xc00d00e00f01001100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000100200000100000000000000100000100000100000100200000000100200300000000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 150 schedule :=
  Lift.checked (k:=149) (rs:=[11, 24, 37, 50, 63, 75, 78, 79, 80, 84, 85, 88, 90, 92, 94, 95, 96, 97, 99, 102, 103, 105, 117, 130, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=149) (rs:=[11, 24, 37, 50, 63, 75, 78, 79, 80, 84, 85, 88, 90, 92, 94, 95, 96, 97, 99, 102, 103, 105, 117, 130, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 150 schedule 4447 (start 22) gridRef13x071 := runRef13x071

theorem grid : Lift.gate 150 14 22 frame split 41865
    (Carrier.stop 150 schedule gridRef13x071) = true := by decide +kernel

theorem entered : Lift.Entry rule 41865 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-10,36,33⟩ 149 22 41865
    (Carrier.stop 150 schedule gridRef13x071) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41865 ≤ 149 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41865 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 78, 79, 80, 84, 85, 88, 90, 92, 94, 95, 96, 97, 99, 102, 103, 105]

theorem transferred : RawEntry witness split 41865 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41865 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41865 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=41865) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41865+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=41865) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 149 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41865 frame ∧
      Highway (fun i => orbit v (41865+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=149) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x071
