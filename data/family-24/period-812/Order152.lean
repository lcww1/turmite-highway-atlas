import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder152 118 0xa00b00c00000100000000000000100000100200300000000100200000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 1868
#last_grid gridOrder152 runOrder152

namespace Order152
def rule := Lift.literal 117 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 102, 103, 107, 109, 110, 111, 112, 114]
def split : Second.Split 9 := ⟨5,0,7,1,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xa00b00c00000100000000000000100000100200300000000100200000000000100200300400500600700800900a00b00c00d00000100200300400500000000000000100200000100200300400000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 118 schedule :=
  Lift.checked (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 102, 103, 107, 109, 110, 111, 112, 114]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 102, 103, 107, 109, 110, 111, 112, 114]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 118 schedule 1868 (start 14) gridOrder152 := runOrder152

theorem grid : Lift.gate 118 13 14 frame split 19701
    (Carrier.stop 118 schedule gridOrder152) = true := by decide +kernel

theorem entered : Lift.Entry rule 19701 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,30,25⟩ 117 14 19701
    (Carrier.stop 118 schedule gridOrder152) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 19701 ≤ 117 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 19701 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 114 [9, 20, 31, 42, 53, 63, 66, 71, 74, 75, 76, 77, 83, 97, 98, 99, 102, 103, 107, 109, 110, 111, 112, 114]

theorem transferred : RawEntry witness split 19701 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 19701 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 19701 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19701) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (19701+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=19701) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 117 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 19701 frame ∧
      Highway (fun i => orbit v (19701+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=117) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order152
