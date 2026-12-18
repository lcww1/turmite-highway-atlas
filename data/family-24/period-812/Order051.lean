import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder051 130 0xa00b00000100200300400000000100000100200000000000000000100200300400500600000000100000000000000000000100000000100200300400000100200300000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 13 "" 16384 2223
#last_grid gridOrder051 runOrder051

namespace Order051
def rule := Lift.literal 129 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 112, 113, 114, 115, 116, 119, 121, 122, 127]
def split : Second.Split 9 := ⟨0,5,1,6,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xa00b00000100200300400000000100000100200000000000000000100200300400500600000000100000000000000000000100000000100200300400000100200300000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 112, 113, 114, 115, 116, 119, 121, 122, 127]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=129) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 112, 113, 114, 115, 116, 119, 121, 122, 127]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 2223 (start 13) gridOrder051 := runOrder051

theorem grid : Lift.gate 130 13 13 frame split 18035
    (Carrier.stop 130 schedule gridOrder051) = true := by decide +kernel

theorem entered : Lift.Entry rule 18035 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,23,28⟩ 129 13 18035
    (Carrier.stop 130 schedule gridOrder051) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18035 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18035 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 127 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 89, 94, 95, 97, 98, 99, 100, 101, 102, 104, 105, 112, 113, 114, 115, 116, 119, 121, 122, 127]

theorem transferred : RawEntry witness split 18035 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18035 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18035 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18035) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18035+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=18035) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18035 frame ∧
      Highway (fun i => orbit v (18035+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order051
