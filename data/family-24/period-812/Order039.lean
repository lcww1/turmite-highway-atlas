import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder039 116 0xa00000100200000000100200300400500600000100200300400500600700800900000100000000000000000000100200000000000100200300000100000000000000100000000100200000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 2487
#last_grid gridOrder039 runOrder039

namespace Order039
def rule := Lift.literal 115 [9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 72, 73, 74, 75, 77, 81, 82, 83, 86, 87, 88, 89, 90, 91, 93, 103, 110, 111, 114]
def split : Second.Split 9 := ⟨0,3,9,6,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00000100200000000100200300400500600000100200300400500600700800900000100000000000000000000100200000000000100200300000100000000000000100000000100200000100000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 116 schedule :=
  Lift.checked (k:=115) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 72, 73, 74, 75, 77, 81, 82, 83, 86, 87, 88, 89, 90, 91, 93, 103, 110, 111, 114]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=115) (rs:=[9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 72, 73, 74, 75, 77, 81, 82, 83, 86, 87, 88, 89, 90, 91, 93, 103, 110, 111, 114]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 116 schedule 2487 (start 11) gridOrder039 := runOrder039

theorem grid : Lift.gate 116 13 11 frame split 21991
    (Carrier.stop 116 schedule gridOrder039) = true := by decide +kernel

theorem entered : Lift.Entry rule 21991 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,29,30⟩ 115 11 21991
    (Carrier.stop 116 schedule gridOrder039) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21991 ≤ 115 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21991 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 114 [9, 20, 31, 42, 53, 63, 64, 66, 69, 70, 72, 73, 74, 75, 77, 81, 82, 83, 86, 87, 88, 89, 90, 91, 93, 103, 110, 111, 114]

theorem transferred : RawEntry witness split 21991 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21991 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21991 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21991) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21991+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=21991) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 115 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21991 frame ∧
      Highway (fun i => orbit v (21991+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=115) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order039
