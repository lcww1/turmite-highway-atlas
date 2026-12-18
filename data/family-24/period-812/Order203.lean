import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder203 160 0xa00b00c00d00e00f01000000000100200300400500600000100200300000000000100200300000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 6646
#last_grid gridOrder203 runOrder203

namespace Order203
def rule := Lift.literal 159 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 134, 138, 139, 140, 144, 151, 152]
def split : Second.Split 9 := ⟨2,4,3,4,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,11),.north⟩
def schedule := 0xa00b00c00d00e00f01000000000100200300400500600000100200300000000000100200300000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 134, 138, 139, 140, 144, 151, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=159) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 134, 138, 139, 140, 144, 151, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 6646 (start 21) gridOrder203 := runOrder203

theorem grid : Lift.gate 160 19 21 frame split 51707
    (Carrier.stop 160 schedule gridOrder203) = true := by decide +kernel

theorem entered : Lift.Entry rule 51707 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-21,45,40⟩ 159 21 51707
    (Carrier.stop 160 schedule gridOrder203) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51707 ≤ 159 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51707 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 134, 138, 139, 140, 144, 151, 152]

theorem transferred : RawEntry witness split 51707 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51707 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51707 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=51707) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51707+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=51707) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 159 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51707 frame ∧
      Highway (fun i => orbit v (51707+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=159) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order203
