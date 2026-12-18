import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder258 130 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00000000100200000000000000000000100200000000100000100200300000100200300400000000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 27 "" 16384 5744
#last_grid gridOrder258 runOrder258

namespace Order258
def rule := Lift.literal 129 [9, 20, 31, 42, 53, 66, 67, 72, 76, 78, 79, 82, 83, 84, 85, 86, 87, 90, 91, 103, 114, 125]
def split : Second.Split 9 := ⟨3,6,1,3,1,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,-23),.east⟩
def schedule := 0xa00b00c00d00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00000000100200000000000000000000100200000000100000100200300000100200300400000000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[9, 20, 31, 42, 53, 66, 67, 72, 76, 78, 79, 82, 83, 84, 85, 86, 87, 90, 91, 103, 114, 125]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=129) (rs:=[9, 20, 31, 42, 53, 66, 67, 72, 76, 78, 79, 82, 83, 84, 85, 86, 87, 90, 91, 103, 114, 125]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 5744 (start 27) gridOrder258 := runOrder258

theorem grid : Lift.gate 130 15 27 frame split 55670
    (Carrier.stop 130 schedule gridOrder258) = true := by decide +kernel

theorem entered : Lift.Entry rule 55670 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-26,38,55⟩ 129 27 55670
    (Carrier.stop 130 schedule gridOrder258) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55670 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55670 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 93 [9, 20, 31, 42, 53, 66, 67, 72, 76, 78, 79, 82, 83, 84, 85, 86, 87, 90, 91]

theorem transferred : RawEntry witness split 55670 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55670 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55670 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=55670) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55670+i)) 812 (2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=55670) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55670 frame ∧
      Highway (fun i => orbit v (55670+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order258
