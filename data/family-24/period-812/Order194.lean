import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder194 137 0xa00b00c00d00000000100000100200300000000000100000000100200300400000100200000000000100200300000000000000000000000100200000100200300400000000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 17 "" 16384 4894
#last_grid gridOrder194 runOrder194

namespace Order194
def rule := Lift.literal 136 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 112, 115, 120, 121, 123, 124, 125, 129, 131, 132]
def split : Second.Split 9 := ⟨4,4,5,2,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00b00c00d00000000100000100200300000000000100000000100200300400000100200000000000100200300000000000000000000000100200000100200300400000000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 137 schedule :=
  Lift.checked (k:=136) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 112, 115, 120, 121, 123, 124, 125, 129, 131, 132]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=136) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 112, 115, 120, 121, 123, 124, 125, 129, 131, 132]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 137 schedule 4894 (start 17) gridOrder194 := runOrder194

theorem grid : Lift.gate 137 13 17 frame split 34797
    (Carrier.stop 137 schedule gridOrder194) = true := by decide +kernel

theorem entered : Lift.Entry rule 34797 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,34,39⟩ 136 17 34797
    (Carrier.stop 137 schedule gridOrder194) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34797 ≤ 136 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34797 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 132 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 112, 115, 120, 121, 123, 124, 125, 129, 131, 132]

theorem transferred : RawEntry witness split 34797 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34797 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34797 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=34797) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34797+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=34797) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 136 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34797 frame ∧
      Highway (fun i => orbit v (34797+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=136) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order194
