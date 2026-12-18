import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder220 144 0xa00000000100000000000100000100000000000000000100000100000100200300000100000000100200000000000000000100000000000100200300000100200300400500600700800900a00000100000100000100000100200300400500600700000100000100000100000100200300000000000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 3863
#last_grid gridOrder220 runOrder220

namespace Order220
def rule := Lift.literal 143 [9, 20, 31, 42, 53, 63, 64, 66, 67, 68, 72, 74, 76, 78, 86, 88, 90, 92, 103, 107, 108, 109, 111, 112, 113, 114, 115, 118, 119, 121, 125, 127, 129, 130, 131, 132, 133, 135, 137, 138, 139, 141, 142]
def split : Second.Split 9 := ⟨2,6,0,4,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0xa00000000100000000000100000100000000000000000100000100000100200300000100000000100200000000000000000100000000000100200300000100200300400500600700800900a00000100000100000100000100200300400500600700000100000100000100000100200300000000000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 144 schedule :=
  Lift.checked (k:=143) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 67, 68, 72, 74, 76, 78, 86, 88, 90, 92, 103, 107, 108, 109, 111, 112, 113, 114, 115, 118, 119, 121, 125, 127, 129, 130, 131, 132, 133, 135, 137, 138, 139, 141, 142]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=143) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 67, 68, 72, 74, 76, 78, 86, 88, 90, 92, 103, 107, 108, 109, 111, 112, 113, 114, 115, 118, 119, 121, 125, 127, 129, 130, 131, 132, 133, 135, 137, 138, 139, 141, 142]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 144 schedule 3863 (start 21) gridOrder220 := runOrder220

theorem grid : Lift.gate 144 24 21 frame split 33940
    (Carrier.stop 144 schedule gridOrder220) = true := by decide +kernel

theorem entered : Lift.Entry rule 33940 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,39,35⟩ 143 21 33940
    (Carrier.stop 144 schedule gridOrder220) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33940 ≤ 143 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33940 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 142 [9, 20, 31, 42, 53, 63, 64, 66, 67, 68, 72, 74, 76, 78, 86, 88, 90, 92, 103, 107, 108, 109, 111, 112, 113, 114, 115, 118, 119, 121, 125, 127, 129, 130, 131, 132, 133, 135, 137, 138, 139, 141, 142]

theorem transferred : RawEntry witness split 33940 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33940 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33940 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=33940) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33940+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=33940) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 143 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33940 frame ∧
      Highway (fun i => orbit v (33940+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=143) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order220
