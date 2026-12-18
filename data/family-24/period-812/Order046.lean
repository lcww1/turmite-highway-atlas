import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder046 169 0xa00b00c00000000100200300000000100200000000000100200000100200000000100000000000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000100200300400500600000100000100000000100200000000000100200300000000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 25 "" 16384 7376
#last_grid gridOrder046 runOrder046

namespace Order046
def rule := Lift.literal 168 [9, 20, 31, 42, 53, 65, 67, 68, 70, 71, 75, 76, 77, 80, 81, 83, 85, 92, 93, 103, 114, 125, 138, 143, 144, 145, 147, 148, 151, 154, 155, 156, 159, 160, 164, 165]
def split : Second.Split 9 := ⟨6,3,3,0,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,1),.north⟩
def schedule := 0xa00b00c00000000100200300000000100200000000000100200000100200000000100000000000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900000000100200300400500600000100000100000000100200000000000100200300000000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[9, 20, 31, 42, 53, 65, 67, 68, 70, 71, 75, 76, 77, 80, 81, 83, 85, 92, 93, 103, 114, 125, 138, 143, 144, 145, 147, 148, 151, 154, 155, 156, 159, 160, 164, 165]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=168) (rs:=[9, 20, 31, 42, 53, 65, 67, 68, 70, 71, 75, 76, 77, 80, 81, 83, 85, 92, 93, 103, 114, 125, 138, 143, 144, 145, 147, 148, 151, 154, 155, 156, 159, 160, 164, 165]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 7376 (start 25) gridOrder046 := runOrder046

theorem grid : Lift.gate 169 35 25 frame split 57043
    (Carrier.stop 169 schedule gridOrder046) = true := by decide +kernel

theorem entered : Lift.Entry rule 57043 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-27,41,52⟩ 168 25 57043
    (Carrier.stop 169 schedule gridOrder046) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57043 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57043 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 165 [9, 20, 31, 42, 53, 65, 67, 68, 70, 71, 75, 76, 77, 80, 81, 83, 85, 92, 93, 103, 114, 125, 138, 143, 144, 145, 147, 148, 151, 154, 155, 156, 159, 160, 164, 165]

theorem transferred : RawEntry witness split 57043 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57043 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57043 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=57043) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57043+i)) 812 (2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=57043) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57043 frame ∧
      Highway (fun i => orbit v (57043+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order046
