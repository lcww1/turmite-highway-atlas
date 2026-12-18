import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder026 157 0xa00b00000100000000000100200000100200300400000100200000100000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000000100200000000100000000100200000100200300000100000000100000100200300000100000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 4913
#last_grid gridOrder026 runOrder026

namespace Order026
def rule := Lift.literal 156 [9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 72, 74, 75, 77, 81, 84, 85, 87, 88, 91, 92, 93, 103, 114, 125, 135, 137, 139, 142, 147, 150, 151, 152, 154]
def split : Second.Split 9 := ⟨0,2,6,6,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-27),.south⟩
def schedule := 0xa00b00000100000000000100200000100200300400000100200000100000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000000100200000000100000000100200000100200300000100000000100000100200300000100000000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 72, 74, 75, 77, 81, 84, 85, 87, 88, 91, 92, 93, 103, 114, 125, 135, 137, 139, 142, 147, 150, 151, 152, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=156) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 72, 74, 75, 77, 81, 84, 85, 87, 88, 91, 92, 93, 103, 114, 125, 135, 137, 139, 142, 147, 150, 151, 152, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 4913 (start 13) gridOrder026 := runOrder026

theorem grid : Lift.gate 157 15 13 frame split 39963
    (Carrier.stop 157 schedule gridOrder026) = true := by decide +kernel

theorem entered : Lift.Entry rule 39963 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-30,35,39⟩ 156 13 39963
    (Carrier.stop 157 schedule gridOrder026) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39963 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39963 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [9, 20, 31, 42, 53, 63, 64, 65, 66, 68, 72, 74, 75, 77, 81, 84, 85, 87, 88, 91, 92, 93, 103, 114, 125, 135, 137, 139, 142, 147, 150, 151, 152, 154]

theorem transferred : RawEntry witness split 39963 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39963 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39963 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=39963) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39963+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=39963) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39963 frame ∧
      Highway (fun i => orbit v (39963+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order026
