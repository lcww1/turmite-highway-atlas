import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder185 134 0xa00b00000100200300000100200000000100200000100200300400000100000000100200300000100200000100200300000000000100000000100000000100000000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 20 "" 16384 3560
#last_grid gridOrder185 runOrder185

namespace Order185
def rule := Lift.literal 133 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 91, 93, 94, 96, 97, 99, 100, 101, 105, 108, 112, 113, 115, 120, 123, 124, 127, 131]
def split : Second.Split 9 := ⟨2,2,5,4,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00b00000100200300000100200000000100200000100200300400000100000000100200300000100200000100200300000000000100000000100000000100000000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 91, 93, 94, 96, 97, 99, 100, 101, 105, 108, 112, 113, 115, 120, 123, 124, 127, 131]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=133) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 91, 93, 94, 96, 97, 99, 100, 101, 105, 108, 112, 113, 115, 120, 123, 124, 127, 131]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 3560 (start 20) gridOrder185 := runOrder185

theorem grid : Lift.gate 134 13 20 frame split 31085
    (Carrier.stop 134 schedule gridOrder185) = true := by decide +kernel

theorem entered : Lift.Entry rule 31085 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,38,32⟩ 133 20 31085
    (Carrier.stop 134 schedule gridOrder185) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31085 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31085 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 131 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 91, 93, 94, 96, 97, 99, 100, 101, 105, 108, 112, 113, 115, 120, 123, 124, 127, 131]

theorem transferred : RawEntry witness split 31085 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31085 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31085 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=31085) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31085+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=31085) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31085 frame ∧
      Highway (fun i => orbit v (31085+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order185
