import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder118 164 0xa00b00000000100200000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000000000000000100000100000000000000100000000000100200000100200000000000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 26 "" 16384 9366
#last_grid gridOrder118 runOrder118

namespace Order118
def rule := Lift.literal 163 [9, 20, 31, 42, 53, 64, 65, 66, 67, 68, 71, 74, 75, 76, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 103, 114, 125, 136, 147, 156, 157, 160, 161]
def split : Second.Split 9 := ⟨5,4,1,1,3,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,28),.west⟩
def schedule := 0xa00b00000000100200000000100200300400500600700800000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00b00c00d00000000000000000100000100000000000000100000000000100200000100200000000000000000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 164 schedule :=
  Lift.checked (k:=163) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 67, 68, 71, 74, 75, 76, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 103, 114, 125, 136, 147, 156, 157, 160, 161]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=163) (rs:=[9, 20, 31, 42, 53, 64, 65, 66, 67, 68, 71, 74, 75, 76, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 103, 114, 125, 136, 147, 156, 157, 160, 161]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 164 schedule 9366 (start 26) gridOrder118 := runOrder118

theorem grid : Lift.gate 164 17 26 frame split 67112
    (Carrier.stop 164 schedule gridOrder118) = true := by decide +kernel

theorem entered : Lift.Entry rule 67112 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-16,43,50⟩ 163 26 67112
    (Carrier.stop 164 schedule gridOrder118) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67112 ≤ 163 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67112 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 161 [9, 20, 31, 42, 53, 64, 65, 66, 67, 68, 71, 74, 75, 76, 78, 79, 80, 81, 83, 85, 86, 87, 88, 89, 103, 114, 125, 136, 147, 156, 157, 160, 161]

theorem transferred : RawEntry witness split 67112 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67112 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67112 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=67112) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67112+i)) 812 (-2,2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=67112) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 163 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67112 frame ∧
      Highway (fun i => orbit v (67112+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=163) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order118
