import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder085 152 0xa00000100000000000100000000100200300000000000100200000100000000000000100000100000100000100000000100200300000100200300400500600000100200300400500000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 25 "" 16384 4099
#last_grid gridOrder085 runOrder085

namespace Order085
def rule := Lift.literal 151 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 116, 120, 121, 123, 125, 127, 129, 130, 131, 132, 134, 137, 138, 139, 143, 144, 146, 147, 148, 150]
def split : Second.Split 9 := ⟨5,7,4,1,0,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00000100000000000100000000100200300000000000100200000100000000000000100000100000100000100000000100200300000100200300400500600000100200300400500000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 116, 120, 121, 123, 125, 127, 129, 130, 131, 132, 134, 137, 138, 139, 143, 144, 146, 147, 148, 150]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=151) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 116, 120, 121, 123, 125, 127, 129, 130, 131, 132, 134, 137, 138, 139, 143, 144, 146, 147, 148, 150]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 4099 (start 25) gridOrder085 := runOrder085

theorem grid : Lift.gate 152 13 25 frame split 33671
    (Carrier.stop 152 schedule gridOrder085) = true := by decide +kernel

theorem entered : Lift.Entry rule 33671 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-16,37,34⟩ 151 25 33671
    (Carrier.stop 152 schedule gridOrder085) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33671 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33671 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 150 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 116, 120, 121, 123, 125, 127, 129, 130, 131, 132, 134, 137, 138, 139, 143, 144, 146, 147, 148, 150]

theorem transferred : RawEntry witness split 33671 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33671 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33671 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=33671) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33671+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=33671) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33671 frame ∧
      Highway (fun i => orbit v (33671+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order085
