import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder268 143 0xa00000100000000000000100200300400500600700800000100000100200300000100200000000000100000100200300400500600700800900a00000100200300400500600700800900000000100000000100000100200300000100200300400500600000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 16 "" 16384 2380
#last_grid gridOrder268 runOrder268

namespace Order268
def rule := Lift.literal 142 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 103, 114, 116, 117, 118, 121, 125, 127, 136, 137, 138, 139, 141]
def split : Second.Split 9 := ⟨3,5,1,3,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xa00000100000000000000100200300400500600700800000100000100200300000100200000000000100000100200300400500600700800900a00000100200300400500600700800900000000100000000100000100200300000100200300400500600000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 143 schedule :=
  Lift.checked (k:=142) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 103, 114, 116, 117, 118, 121, 125, 127, 136, 137, 138, 139, 141]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=142) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 103, 114, 116, 117, 118, 121, 125, 127, 136, 137, 138, 139, 141]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 143 schedule 2380 (start 16) gridOrder268 := runOrder268

theorem grid : Lift.gate 143 16 16 frame split 21478
    (Carrier.stop 143 schedule gridOrder268) = true := by decide +kernel

theorem entered : Lift.Entry rule 21478 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-13,35,24⟩ 142 16 21478
    (Carrier.stop 143 schedule gridOrder268) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21478 ≤ 142 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21478 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 141 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 103, 114, 116, 117, 118, 121, 125, 127, 136, 137, 138, 139, 141]

theorem transferred : RawEntry witness split 21478 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21478 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21478 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21478) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21478+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21478) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 142 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21478 frame ∧
      Highway (fun i => orbit v (21478+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=142) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order268
