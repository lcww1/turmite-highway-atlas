import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder180 104 0xa00b00c00d00e00f01001101201300000100000000100000100000100200300400000000100200000100000100200000000100200300400500000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1351
#last_grid gridOrder180 runOrder180

namespace Order180
def rule := Lift.literal 103 [9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 75, 77, 80, 81, 86, 88, 90, 91, 93]
def split : Second.Split 9 := ⟨4,5,9,2,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00d00e00f01001101201300000100000000100000100000100200300400000000100200000100000100200000000100200300400500000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 104 schedule :=
  Lift.checked (k:=103) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 75, 77, 80, 81, 86, 88, 90, 91, 93]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=103) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 75, 77, 80, 81, 86, 88, 90, 91, 93]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 104 schedule 1351 (start 11) gridOrder180 := runOrder180

theorem grid : Lift.gate 104 13 11 frame split 13347
    (Carrier.stop 104 schedule gridOrder180) = true := by decide +kernel

theorem entered : Lift.Entry rule 13347 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,21,26⟩ 103 11 13347
    (Carrier.stop 104 schedule gridOrder180) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 13347 ≤ 103 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 13347 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 65, 71, 72, 75, 77, 80, 81, 86, 88, 90, 91, 93]

theorem transferred : RawEntry witness split 13347 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 13347 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 13347 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13347) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (13347+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=13347) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 103 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 13347 frame ∧
      Highway (fun i => orbit v (13347+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=103) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order180
