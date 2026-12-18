import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder077 121 0xa00000000000100200000000000100200300400000100200300000100200300000000000100000000100200000000100200300400000100000100000100200000000100200300000100200000000100200000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 23 "" 16384 4415
#last_grid gridOrder077 runOrder077

namespace Order077
def rule := Lift.literal 120 [9, 20, 31, 42, 53, 63, 66, 69, 70, 73, 77, 78, 81, 83, 85, 90, 91, 94, 95, 97, 98, 99, 103, 107, 112, 113, 114, 117, 118, 119]
def split : Second.Split 9 := ⟨6,0,2,0,7,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-5),.south⟩
def schedule := 0xa00000000000100200000000000100200300400000100200300000100200300000000000100000000100200000000100200300400000100000100000100200000000100200300000100200000000100200000100200000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 121 schedule :=
  Lift.checked (k:=120) (rs:=[9, 20, 31, 42, 53, 63, 66, 69, 70, 73, 77, 78, 81, 83, 85, 90, 91, 94, 95, 97, 98, 99, 103, 107, 112, 113, 114, 117, 118, 119]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=120) (rs:=[9, 20, 31, 42, 53, 63, 66, 69, 70, 73, 77, 78, 81, 83, 85, 90, 91, 94, 95, 97, 98, 99, 103, 107, 112, 113, 114, 117, 118, 119]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 121 schedule 4415 (start 23) gridOrder077 := runOrder077

theorem grid : Lift.gate 121 18 23 frame split 36299
    (Carrier.stop 121 schedule gridOrder077) = true := by decide +kernel

theorem entered : Lift.Entry rule 36299 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-11,39,32⟩ 120 23 36299
    (Carrier.stop 121 schedule gridOrder077) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 36299 ≤ 120 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 36299 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 119 [9, 20, 31, 42, 53, 63, 66, 69, 70, 73, 77, 78, 81, 83, 85, 90, 91, 94, 95, 97, 98, 99, 103, 107, 112, 113, 114, 117, 118, 119]

theorem transferred : RawEntry witness split 36299 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 36299 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 36299 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=36299) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (36299+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=36299) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 120 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 36299 frame ∧
      Highway (fun i => orbit v (36299+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=120) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order077
