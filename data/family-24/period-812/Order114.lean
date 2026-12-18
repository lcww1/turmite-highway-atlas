import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder114 126 0xa00b00c00d00000100200000000100200300400500000000100200300000000000000000000000100200000100200300400000000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 2844
#last_grid gridOrder114 runOrder114

namespace Order114
def rule := Lift.literal 125 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 117, 118, 121]
def split : Second.Split 9 := ⟨5,4,5,1,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xa00b00c00d00000100200000000100200300400500000000100200300000000000000000000000100200000100200300400000000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 126 schedule :=
  Lift.checked (k:=125) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 117, 118, 121]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=125) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 117, 118, 121]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 126 schedule 2844 (start 12) gridOrder114 := runOrder114

theorem grid : Lift.gate 126 13 12 frame split 23129
    (Carrier.stop 126 schedule gridOrder114) = true := by decide +kernel

theorem entered : Lift.Entry rule 23129 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,23,34⟩ 125 12 23129
    (Carrier.stop 126 schedule gridOrder114) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23129 ≤ 125 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23129 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 121 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 117, 118, 121]

theorem transferred : RawEntry witness split 23129 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23129 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23129 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23129) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23129+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=23129) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 125 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23129 frame ∧
      Highway (fun i => orbit v (23129+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=125) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order114
