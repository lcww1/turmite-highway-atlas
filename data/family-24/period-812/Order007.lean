import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder007 157 0xa00b00000000000000100000000100000100000100200000000100200300000000000100200300000100200000000000000100200000100000100200300000000100200300400500600700800900a00000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 22 "" 16384 5860
#last_grid gridOrder007 runOrder007

namespace Order007
def rule := Lift.literal 156 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 114, 115, 119, 121, 124, 125, 126, 127, 130, 134, 135, 136, 140, 141, 144, 146, 148, 149, 151, 152, 153, 154]
def split : Second.Split 9 := ⟨0,0,7,6,7,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-16),.south⟩
def schedule := 0xa00b00000000000000100000000100000100000100200000000100200300000000000100200300000100200000000000000100200000100000100200300000000100200300400500600700800900a00000100200300400500600700800900000000100000000100200000000100000100000100000000100200000000100200000100200300000000100000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 114, 115, 119, 121, 124, 125, 126, 127, 130, 134, 135, 136, 140, 141, 144, 146, 148, 149, 151, 152, 153, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=156) (rs:=[9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 114, 115, 119, 121, 124, 125, 126, 127, 130, 134, 135, 136, 140, 141, 144, 146, 148, 149, 151, 152, 153, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 5860 (start 22) gridOrder007 := runOrder007

theorem grid : Lift.gate 157 16 22 frame split 42481
    (Carrier.stop 157 schedule gridOrder007) = true := by decide +kernel

theorem entered : Lift.Entry rule 42481 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-20,33,37⟩ 156 22 42481
    (Carrier.stop 157 schedule gridOrder007) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42481 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42481 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [9, 20, 31, 42, 53, 64, 66, 67, 71, 74, 75, 78, 79, 81, 83, 85, 86, 89, 90, 92, 93, 103, 114, 115, 119, 121, 124, 125, 126, 127, 130, 134, 135, 136, 140, 141, 144, 146, 148, 149, 151, 152, 153, 154]

theorem transferred : RawEntry witness split 42481 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42481 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42481 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=42481) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42481+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=42481) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42481 frame ∧
      Highway (fun i => orbit v (42481+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order007
