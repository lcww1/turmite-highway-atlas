import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder015 135 0xa00000100000100000100000100200300400000100000000100000100200300400000000100200000100000100000100200300000000100200000000000000000100200300400500600000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 5892
#last_grid gridOrder015 runOrder015

namespace Order015
def rule := Lift.literal 134 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 92, 93, 94, 95, 96, 99, 100, 104, 106, 108, 111, 112, 117, 119, 120, 122, 127, 129, 131, 133]
def split : Second.Split 9 := ⟨0,1,5,6,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xa00000100000100000100000100200300400000100000000100000100200300400000000100200000100000100000100200300000000100200000000000000000100200300400500600000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 135 schedule :=
  Lift.checked (k:=134) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 92, 93, 94, 95, 96, 99, 100, 104, 106, 108, 111, 112, 117, 119, 120, 122, 127, 129, 131, 133]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=134) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 92, 93, 94, 95, 96, 99, 100, 104, 106, 108, 111, 112, 117, 119, 120, 122, 127, 129, 131, 133]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 135 schedule 5892 (start 21) gridOrder015 := runOrder015

theorem grid : Lift.gate 135 18 21 frame split 50949
    (Carrier.stop 135 schedule gridOrder015) = true := by decide +kernel

theorem entered : Lift.Entry rule 50949 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-22,42,48⟩ 134 21 50949
    (Carrier.stop 135 schedule gridOrder015) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50949 ≤ 134 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50949 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 133 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 92, 93, 94, 95, 96, 99, 100, 104, 106, 108, 111, 112, 117, 119, 120, 122, 127, 129, 131, 133]

theorem transferred : RawEntry witness split 50949 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50949 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50949 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50949) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50949+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=50949) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 134 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50949 frame ∧
      Highway (fun i => orbit v (50949+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=134) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order015
