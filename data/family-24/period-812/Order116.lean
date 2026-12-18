import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder116 178 0xa00b00c00d00e00f00000000100000000100000100000000100000100000100000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 27 "" 16384 6179
#last_grid gridOrder116 runOrder116

namespace Order116
def rule := Lift.literal 177 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 162, 163, 165, 167, 168, 170, 171]
def split : Second.Split 9 := ⟨5,4,3,1,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,22),.north⟩
def schedule := 0xa00b00c00d00e00f00000000100000000100000100000000100000100000100000100200000100000100200300400000100000100200000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000100000100000100200300400000100000000100000000100200000100200000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 178 schedule :=
  Lift.checked (k:=177) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 162, 163, 165, 167, 168, 170, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=177) (rs:=[9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 162, 163, 165, 167, 168, 170, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 178 schedule 6179 (start 27) gridOrder116 := runOrder116

theorem grid : Lift.gate 178 13 27 frame split 47101
    (Carrier.stop 178 schedule gridOrder116) = true := by decide +kernel

theorem entered : Lift.Entry rule 47101 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-15,39,39⟩ 177 27 47101
    (Carrier.stop 178 schedule gridOrder116) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47101 ≤ 177 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47101 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [9, 20, 31, 42, 53, 65, 66, 67, 70, 71, 72, 75, 78, 79, 81, 82, 84, 89, 91, 93, 103, 114, 125, 136, 141, 144, 146, 151, 153, 156, 158, 160, 162, 163, 165, 167, 168, 170, 171]

theorem transferred : RawEntry witness split 47101 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47101 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47101 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=47101) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47101+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=47101) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 177 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47101 frame ∧
      Highway (fun i => orbit v (47101+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=177) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order116
