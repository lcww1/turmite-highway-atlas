import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder134 118 0xa00b00c00000000000100200300000000100000000100000100000000000100000100200000100200000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 2386
#last_grid gridOrder134 runOrder134

namespace Order134
def rule := Lift.literal 117 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 102, 104, 105, 107, 108, 112, 113, 114]
def split : Second.Split 9 := ⟨5,2,5,1,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00b00c00000000000100200300000000100000000100000100000000000100000100200000100200000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 118 schedule :=
  Lift.checked (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 102, 104, 105, 107, 108, 112, 113, 114]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=117) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 102, 104, 105, 107, 108, 112, 113, 114]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 118 schedule 2386 (start 12) gridOrder134 := runOrder134

theorem grid : Lift.gate 118 13 12 frame split 20273
    (Carrier.stop 118 schedule gridOrder134) = true := by decide +kernel

theorem entered : Lift.Entry rule 20273 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,23,32⟩ 117 12 20273
    (Carrier.stop 118 schedule gridOrder134) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20273 ≤ 117 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20273 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 114 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 93, 96, 98, 99, 100, 102, 104, 105, 107, 108, 112, 113, 114]

theorem transferred : RawEntry witness split 20273 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20273 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20273 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=20273) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20273+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=20273) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 117 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20273 frame ∧
      Highway (fun i => orbit v (20273+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=117) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order134
