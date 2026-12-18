import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder041 118 0xa00000000000100000000000100000000100000000000100200300400500600700800900000000100000000100000100200300000100200300400500600000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1303
#last_grid gridOrder041 runOrder041

namespace Order041
def rule := Lift.literal 117 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 103, 104, 105, 107, 108, 110, 111, 112, 114, 115, 116]
def split : Second.Split 9 := ⟨6,3,8,0,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xa00000000000100000000000100000000100000000000100200300400500600700800900000000100000000100000100200300000100200300400500600000000100000100000000000100200300000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 118 schedule :=
  Lift.checked (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 103, 104, 105, 107, 108, 110, 111, 112, 114, 115, 116]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 103, 104, 105, 107, 108, 110, 111, 112, 114, 115, 116]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 118 schedule 1303 (start 11) gridOrder041 := runOrder041

theorem grid : Lift.gate 118 19 11 frame split 13744
    (Carrier.stop 118 schedule gridOrder041) = true := by decide +kernel

theorem entered : Lift.Entry rule 13744 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,27,23⟩ 117 11 13744
    (Carrier.stop 118 schedule gridOrder041) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13744 ≤ 117 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13744 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 116 [9, 20, 31, 42, 53, 63, 64, 65, 69, 70, 71, 73, 75, 76, 83, 87, 89, 90, 92, 93, 103, 104, 105, 107, 108, 110, 111, 112, 114, 115, 116]

theorem transferred : RawEntry witness split 13744 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13744 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13744 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13744) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13744+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13744) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 117 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13744 frame ∧
      Highway (fun i => orbit v (13744+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=117) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order041
