import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder216 193 0xa00000100000100000000000100200000000000000100000000000000100200300400000100200300400000100000000100200300000000000100000100000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 9420
#last_grid gridOrder216 runOrder216

namespace Order216
def rule := Lift.literal 192 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 161, 162, 164, 169, 174, 175, 176, 177, 179, 180, 181, 182, 185, 186, 187, 189, 191]
def split : Second.Split 9 := ⟨2,5,6,4,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00000100000100000000000100200000000000000100000000000000100200300400000100200300400000100000000100200300000000000100000100000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 161, 162, 164, 169, 174, 175, 176, 177, 179, 180, 181, 182, 185, 186, 187, 189, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=192) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 161, 162, 164, 169, 174, 175, 176, 177, 179, 180, 181, 182, 185, 186, 187, 189, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 9420 (start 22) gridOrder216 := runOrder216

theorem grid : Lift.gate 193 27 22 frame split 74347
    (Carrier.stop 193 schedule gridOrder216) = true := by decide +kernel

theorem entered : Lift.Entry rule 74347 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-34,43,55⟩ 192 22 74347
    (Carrier.stop 193 schedule gridOrder216) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74347 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74347 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 153, 155, 156, 157, 161, 162, 164, 169, 174, 175, 176, 177, 179, 180, 181, 182, 185, 186, 187, 189, 191]

theorem transferred : RawEntry witness split 74347 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74347 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74347 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=74347) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74347+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=74347) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74347 frame ∧
      Highway (fun i => orbit v (74347+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order216
