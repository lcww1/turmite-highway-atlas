import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder176 186 0xa00b00000000000100000000000100200300400000000000000100000000100200300000000000000100200300400000100000000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 6420
#last_grid gridOrder176 runOrder176

namespace Order176
def rule := Lift.literal 185 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 152, 154, 159, 160, 161, 162, 166, 167, 169, 170, 171, 172, 177, 178, 179, 181, 182, 183]
def split : Second.Split 9 := ⟨2,1,6,4,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,5),.north⟩
def schedule := 0xa00b00000000000100000000000100200300400000000000000100000000100200300000000000000100200300400000100000000100200000100200300000000000000000000100200300400000100000000000000100200300400000100200000100000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600000000000100200300000000100000000100000000100000000100200300400000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 152, 154, 159, 160, 161, 162, 166, 167, 169, 170, 171, 172, 177, 178, 179, 181, 182, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=185) (rs:=[9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 152, 154, 159, 160, 161, 162, 166, 167, 169, 170, 171, 172, 177, 178, 179, 181, 182, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 6420 (start 22) gridOrder176 := runOrder176

theorem grid : Lift.gate 186 27 22 frame split 53403
    (Carrier.stop 186 schedule gridOrder176) = true := by decide +kernel

theorem entered : Lift.Entry rule 53403 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-23,42,44⟩ 185 22 53403
    (Carrier.stop 186 schedule gridOrder176) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53403 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53403 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 183 [9, 20, 31, 42, 53, 64, 69, 70, 72, 73, 75, 76, 78, 79, 83, 84, 85, 92, 103, 114, 119, 121, 124, 129, 130, 131, 132, 134, 139, 140, 141, 142, 143, 144, 148, 151, 152, 154, 159, 160, 161, 162, 166, 167, 169, 170, 171, 172, 177, 178, 179, 181, 182, 183]

theorem transferred : RawEntry witness split 53403 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53403 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53403 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=53403) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53403+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=53403) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53403 frame ∧
      Highway (fun i => orbit v (53403+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order176
