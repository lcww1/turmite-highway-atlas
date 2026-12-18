import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder204 124 0xa00000000100200300000000000100000000100000100200300400500000000100000000100200000100200000000000100000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 3296
#last_grid gridOrder204 runOrder204

namespace Order204
def rule := Lift.literal 123 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 92, 93, 94, 97, 100, 101, 103, 104, 110, 112, 113, 115, 116, 117, 121, 122]
def split : Second.Split 9 := ⟨4,3,5,2,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00000000100200300000000000100000000100000100200300400500000000100000000100200000100200000000000100000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 124 schedule :=
  Lift.checked (k:=123) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 92, 93, 94, 97, 100, 101, 103, 104, 110, 112, 113, 115, 116, 117, 121, 122]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=123) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 92, 93, 94, 97, 100, 101, 103, 104, 110, 112, 113, 115, 116, 117, 121, 122]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 124 schedule 3296 (start 19) gridOrder204 := runOrder204

theorem grid : Lift.gate 124 15 19 frame split 28965
    (Carrier.stop 124 schedule gridOrder204) = true := by decide +kernel

theorem entered : Lift.Entry rule 28965 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-17,35,36⟩ 123 19 28965
    (Carrier.stop 124 schedule gridOrder204) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28965 ≤ 123 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28965 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 122 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 92, 93, 94, 97, 100, 101, 103, 104, 110, 112, 113, 115, 116, 117, 121, 122]

theorem transferred : RawEntry witness split 28965 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28965 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28965 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=28965) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28965+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=28965) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 123 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28965 frame ∧
      Highway (fun i => orbit v (28965+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=123) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order204
