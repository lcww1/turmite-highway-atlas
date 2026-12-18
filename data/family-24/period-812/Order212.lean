import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder212 148 0xa00b00c00d00000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400000100000000100000100000100200000100000100000000000000100200000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 19 "" 16384 6604
#last_grid gridOrder212 runOrder212

namespace Order212
def rule := Lift.literal 147 [9, 20, 31, 42, 53, 64, 66, 67, 70, 71, 72, 73, 75, 77, 80, 82, 84, 85, 87, 92, 103, 114, 125, 136, 143]
def split : Second.Split 9 := ⟨2,5,2,4,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(3,-18),.south⟩
def schedule := 0xa00b00c00d00000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400000100000000100000100000100200000100000100000000000000100200000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 148 schedule :=
  Lift.checked (k:=147) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 70, 71, 72, 73, 75, 77, 80, 82, 84, 85, 87, 92, 103, 114, 125, 136, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=147) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 70, 71, 72, 73, 75, 77, 80, 82, 84, 85, 87, 92, 103, 114, 125, 136, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 148 schedule 6604 (start 19) gridOrder212 := runOrder212

theorem grid : Lift.gate 148 13 19 frame split 50269
    (Carrier.stop 148 schedule gridOrder212) = true := by decide +kernel

theorem entered : Lift.Entry rule 50269 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-19,35,44⟩ 147 19 50269
    (Carrier.stop 148 schedule gridOrder212) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50269 ≤ 147 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50269 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 143 [9, 20, 31, 42, 53, 64, 66, 67, 70, 71, 72, 73, 75, 77, 80, 82, 84, 85, 87, 92, 103, 114, 125, 136, 143]

theorem transferred : RawEntry witness split 50269 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50269 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50269 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50269) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50269+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50269) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 147 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50269 frame ∧
      Highway (fun i => orbit v (50269+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=147) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order212
