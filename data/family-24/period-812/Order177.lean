import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder177 131 0xa00b00c00d00e00f00000100000000100200000100000100000100200300400500600700800900a00000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 20 "" 16384 3196
#last_grid gridOrder177 runOrder177

namespace Order177
def rule := Lift.literal 130 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 114, 116, 118, 121, 122, 124]
def split : Second.Split 9 := ⟨2,1,7,4,6,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-14),.south⟩
def schedule := 0xa00b00c00d00e00f00000100000000100200000100000100000100200300400500600700800900a00000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 131 schedule :=
  Lift.checked (k:=130) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 114, 116, 118, 121, 122, 124]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=130) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 114, 116, 118, 121, 122, 124]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 131 schedule 3196 (start 20) gridOrder177 := runOrder177

theorem grid : Lift.gate 131 13 20 frame split 26261
    (Carrier.stop 131 schedule gridOrder177) = true := by decide +kernel

theorem entered : Lift.Entry rule 26261 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,29,31⟩ 130 20 26261
    (Carrier.stop 131 schedule gridOrder177) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26261 ≤ 130 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26261 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 124 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 114, 116, 118, 121, 122, 124]

theorem transferred : RawEntry witness split 26261 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26261 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26261 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26261) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26261+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=26261) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 130 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26261 frame ∧
      Highway (fun i => orbit v (26261+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=130) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order177
