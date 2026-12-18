import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder018 132 0xa00000100000000000000100200300000000100200000000100000000000000100200300400500600700000100200300400500600700800900a00000000100200300000100200300000000100000100000000000100200000000100000000000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 2055
#last_grid gridOrder018 runOrder018

namespace Order018
def rule := Lift.literal 131 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 72, 73, 76, 77, 78, 80, 82, 83, 87, 91, 92, 103, 111, 112, 113, 114, 116, 117, 120, 121, 125, 126, 127, 128, 130]
def split : Second.Split 9 := ⟨0,1,8,6,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0xa00000100000000000000100200300000000100200000000100000000000000100200300400500600700000100200300400500600700800900a00000000100200300000100200300000000100000100000000000100200000000100000000000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 132 schedule :=
  Lift.checked (k:=131) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 72, 73, 76, 77, 78, 80, 82, 83, 87, 91, 92, 103, 111, 112, 113, 114, 116, 117, 120, 121, 125, 126, 127, 128, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=131) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 72, 73, 76, 77, 78, 80, 82, 83, 87, 91, 92, 103, 111, 112, 113, 114, 116, 117, 120, 121, 125, 126, 127, 128, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 132 schedule 2055 (start 11) gridOrder018 := runOrder018

theorem grid : Lift.gate 132 17 11 frame split 18512
    (Carrier.stop 132 schedule gridOrder018) = true := by decide +kernel

theorem entered : Lift.Entry rule 18512 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,29,27⟩ 131 11 18512
    (Carrier.stop 132 schedule gridOrder018) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18512 ≤ 131 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18512 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 130 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 69, 70, 72, 73, 76, 77, 78, 80, 82, 83, 87, 91, 92, 103, 111, 112, 113, 114, 116, 117, 120, 121, 125, 126, 127, 128, 130]

theorem transferred : RawEntry witness split 18512 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18512 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18512 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18512) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18512+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18512) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 131 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18512 frame ∧
      Highway (fun i => orbit v (18512+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=131) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order018
