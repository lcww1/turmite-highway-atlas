import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder012 120 0xa00b00c00000100000000000000100000000000100000000000000100200300000000100000100200000000100200300400500600000000000100200300000000100000100200000100200000000100200000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 14 "" 16384 2085
#last_grid gridOrder012 runOrder012

namespace Order012
def rule := Lift.literal 119 [9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 92, 95, 97, 98, 102, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 116]
def split : Second.Split 9 := ⟨0,1,2,6,6,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xa00b00c00000100000000000000100000000000100000000000000100200300000000100000100200000000100200300400500600000000000100200300000000100000100200000100200000000100200000100000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 120 schedule :=
  Lift.checked (k:=119) (rs:=[9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 92, 95, 97, 98, 102, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 116]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=119) (rs:=[9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 92, 95, 97, 98, 102, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 116]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 120 schedule 2085 (start 14) gridOrder012 := runOrder012

theorem grid : Lift.gate 120 13 14 frame split 18131
    (Carrier.stop 120 schedule gridOrder012) = true := by decide +kernel

theorem entered : Lift.Entry rule 18131 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,26,25⟩ 119 14 18131
    (Carrier.stop 120 schedule gridOrder012) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18131 ≤ 119 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18131 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 116 [9, 20, 31, 42, 53, 63, 65, 68, 69, 72, 75, 77, 78, 82, 83, 84, 91, 92, 95, 97, 98, 102, 103, 104, 105, 107, 108, 109, 111, 112, 113, 114, 116]

theorem transferred : RawEntry witness split 18131 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18131 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18131 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18131) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18131+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18131) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 119 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18131 frame ∧
      Highway (fun i => orbit v (18131+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=119) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order012
