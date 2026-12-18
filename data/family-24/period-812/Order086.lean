import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder086 184 0xa00000000000000000100000100000000000100200000000100000100200300400000000100000100000100200000000100200300400000100000100200300400000000100200300000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 21 "" 16384 7018
#last_grid gridOrder086 runOrder086

namespace Order086
def rule := Lift.literal 183 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 156, 158, 160, 161, 166, 168, 169, 172, 173, 174, 176, 178, 179, 180, 181, 182]
def split : Second.Split 9 := ⟨5,7,3,1,0,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,9),.north⟩
def schedule := 0xa00000000000000000100000100000000000100200000000100000100200300400000000100000100000100200000000100200300400000100000100200300400000000100200300000100000000100200300400500600000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000000100000000000000100000100000100000100200300400500600000100000000000100000100000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 156, 158, 160, 161, 166, 168, 169, 172, 173, 174, 176, 178, 179, 180, 181, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=183) (rs:=[9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 156, 158, 160, 161, 166, 168, 169, 172, 173, 174, 176, 178, 179, 180, 181, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 7018 (start 21) gridOrder086 := runOrder086

theorem grid : Lift.gate 184 21 21 frame split 51703
    (Carrier.stop 184 schedule gridOrder086) = true := by decide +kernel

theorem entered : Lift.Entry rule 51703 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,41,38⟩ 183 21 51703
    (Carrier.stop 184 schedule gridOrder086) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51703 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51703 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [9, 20, 31, 42, 53, 64, 65, 67, 69, 70, 71, 73, 80, 82, 84, 86, 87, 88, 89, 91, 92, 103, 114, 125, 132, 133, 135, 139, 140, 145, 147, 152, 153, 156, 158, 160, 161, 166, 168, 169, 172, 173, 174, 176, 178, 179, 180, 181, 182]

theorem transferred : RawEntry witness split 51703 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51703 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51703 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=51703) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51703+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=51703) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51703 frame ∧
      Highway (fun i => orbit v (51703+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order086
