import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder189 98 0xa00b00c00d00000000000000100000100000000100000000000000100000100200000100200300400500600000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 11 "" 16384 1239
#last_grid gridOrder189 runOrder189

namespace Order189
def rule := Lift.literal 97 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 75, 78, 80, 81, 82, 83, 85, 86, 88, 90, 91, 92, 93]
def split : Second.Split 9 := ⟨2,2,9,4,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xa00b00c00d00000000000000100000100000000100000000000000100000100200000100200300400500600000000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 98 schedule :=
  Lift.checked (k:=97) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 75, 78, 80, 81, 82, 83, 85, 86, 88, 90, 91, 92, 93]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=97) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 75, 78, 80, 81, 82, 83, 85, 86, 88, 90, 91, 92, 93]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 98 schedule 1239 (start 11) gridOrder189 := runOrder189

theorem grid : Lift.gate 98 13 11 frame split 12359
    (Carrier.stop 98 schedule gridOrder189) = true := by decide +kernel

theorem entered : Lift.Entry rule 12359 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,24⟩ 97 11 12359
    (Carrier.stop 98 schedule gridOrder189) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 12359 ≤ 97 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 12359 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 63, 64, 65, 67, 68, 75, 78, 80, 81, 82, 83, 85, 86, 88, 90, 91, 92, 93]

theorem transferred : RawEntry witness split 12359 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 12359 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 12359 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=12359) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (12359+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=12359) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 97 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 12359 frame ∧
      Highway (fun i => orbit v (12359+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=97) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order189
