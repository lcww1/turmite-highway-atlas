import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder225 141 0xa00000000000000000100200000100200300000000000100000100000000100000000000100000100000100000000100000100000000100200000000100000000000000100000100000000100200300400500000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 16 "" 16384 3955
#last_grid gridOrder225 runOrder225

namespace Order225
def rule := Lift.literal 140 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 94, 96, 97, 98, 99, 101, 102, 105, 106, 108, 110, 111, 113, 115, 117, 118, 119, 121, 122, 124, 126, 127, 128, 132, 135, 136, 137, 138, 139]
def split : Second.Split 9 := ⟨4,1,4,2,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00000000000000000100200000100200300000000000100000100000000100000000000100000100000100000000100000100000000100200000000100000000000000100000100000000100200300400500000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 141 schedule :=
  Lift.checked (k:=140) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 94, 96, 97, 98, 99, 101, 102, 105, 106, 108, 110, 111, 113, 115, 117, 118, 119, 121, 122, 124, 126, 127, 128, 132, 135, 136, 137, 138, 139]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=140) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 94, 96, 97, 98, 99, 101, 102, 105, 106, 108, 110, 111, 113, 115, 117, 118, 119, 121, 122, 124, 126, 127, 128, 132, 135, 136, 137, 138, 139]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 141 schedule 3955 (start 16) gridOrder225 := runOrder225

theorem grid : Lift.gate 141 13 16 frame split 29671
    (Carrier.stop 141 schedule gridOrder225) = true := by decide +kernel

theorem entered : Lift.Entry rule 29671 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-16,36,35⟩ 140 16 29671
    (Carrier.stop 141 schedule gridOrder225) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29671 ≤ 140 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29671 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 139 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 91, 92, 94, 96, 97, 98, 99, 101, 102, 105, 106, 108, 110, 111, 113, 115, 117, 118, 119, 121, 122, 124, 126, 127, 128, 132, 135, 136, 137, 138, 139]

theorem transferred : RawEntry witness split 29671 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29671 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29671 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=29671) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29671+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=29671) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 140 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29671 frame ∧
      Highway (fun i => orbit v (29671+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=140) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order225
