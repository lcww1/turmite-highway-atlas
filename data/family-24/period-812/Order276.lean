import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder276 129 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 4153
#last_grid gridOrder276 runOrder276

namespace Order276
def rule := Lift.literal 128 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 125]
def split : Second.Split 9 := ⟨3,4,3,3,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,4),.north⟩
def schedule := 0xa00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 129 schedule :=
  Lift.checked (k:=128) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 125]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=128) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 125]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 129 schedule 4153 (start 21) gridOrder276 := runOrder276

theorem grid : Lift.gate 129 27 21 frame split 37593
    (Carrier.stop 129 schedule gridOrder276) = true := by decide +kernel

theorem entered : Lift.Entry rule 37593 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-15,40,35⟩ 128 21 37593
    (Carrier.stop 129 schedule gridOrder276) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37593 ≤ 128 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37593 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92]

theorem transferred : RawEntry witness split 37593 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37593 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37593 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=37593) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37593+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=37593) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 128 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37593 frame ∧
      Highway (fun i => orbit v (37593+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=128) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order276
