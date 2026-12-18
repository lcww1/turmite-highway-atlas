import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder154 162 0xa00000100000100200000000000100200000000000100200000100000100200000000100200000100000100000100000000000100000000100000100000000100000100200300000000100000000100200300000000000000000000000100200000100200300400000000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 6898
#last_grid gridOrder154 runOrder154

namespace Order154
def rule := Lift.literal 161 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 113, 114, 118, 120, 121, 123, 125, 126, 128, 129, 130, 132, 134, 136, 139, 140, 143, 145, 148, 149, 150, 153, 154, 155, 158, 160]
def split : Second.Split 9 := ⟨5,0,5,1,7,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xa00000100000100200000000000100200000000000100200000100000100200000000100200000100000100000100000000000100000000100000100000000100000100200300000000100000000100200300000000000000000000000100200000100200300400000000000100200300400000100200000000000000100000000100200000000100200300400000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 162 schedule :=
  Lift.checked (k:=161) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 113, 114, 118, 120, 121, 123, 125, 126, 128, 129, 130, 132, 134, 136, 139, 140, 143, 145, 148, 149, 150, 153, 154, 155, 158, 160]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=161) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 113, 114, 118, 120, 121, 123, 125, 126, 128, 129, 130, 132, 134, 136, 139, 140, 143, 145, 148, 149, 150, 153, 154, 155, 158, 160]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 162 schedule 6898 (start 22) gridOrder154 := runOrder154

theorem grid : Lift.gate 162 13 22 frame split 44961
    (Carrier.stop 162 schedule gridOrder154) = true := by decide +kernel

theorem entered : Lift.Entry rule 44961 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-17,38,41⟩ 161 22 44961
    (Carrier.stop 162 schedule gridOrder154) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44961 ≤ 161 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44961 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 160 [9, 20, 31, 42, 53, 63, 64, 65, 67, 72, 73, 76, 77, 79, 80, 81, 82, 85, 90, 91, 92, 97, 100, 101, 102, 103, 104, 105, 106, 110, 111, 113, 114, 118, 120, 121, 123, 125, 126, 128, 129, 130, 132, 134, 136, 139, 140, 143, 145, 148, 149, 150, 153, 154, 155, 158, 160]

theorem transferred : RawEntry witness split 44961 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44961 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44961 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=44961) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44961+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=44961) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 161 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44961 frame ∧
      Highway (fun i => orbit v (44961+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=161) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order154
