import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder038 134 0xa00b00000100000100000000000000100000100000000000100000000000000100000000000100200300000100000100200300400500600700800900000000000100200000000000000100200000100000000100000000000100000000000000000000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 12 "" 16384 3624
#last_grid gridOrder038 runOrder038

namespace Order038
def rule := Lift.literal 133 [9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 82, 85, 86, 87, 88, 91, 92, 93, 103, 105, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 122, 124, 125, 126, 127, 129, 131]
def split : Second.Split 9 := ⟨6,4,1,0,3,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xa00b00000100000100000000000000100000100000000000100000000000000100000000000100200300000100000100200300400500600700800900000000000100200000000000000100200000100000000100000000000100000000000000000000100200000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 82, 85, 86, 87, 88, 91, 92, 93, 103, 105, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 122, 124, 125, 126, 127, 129, 131]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=133) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 82, 85, 86, 87, 88, 91, 92, 93, 103, 105, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 122, 124, 125, 126, 127, 129, 131]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 3624 (start 12) gridOrder038 := runOrder038

theorem grid : Lift.gate 134 13 12 frame split 28505
    (Carrier.stop 134 schedule gridOrder038) = true := by decide +kernel

theorem entered : Lift.Entry rule 28505 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-21,36,31⟩ 133 12 28505
    (Carrier.stop 134 schedule gridOrder038) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28505 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28505 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 131 [9, 20, 31, 42, 53, 63, 64, 65, 68, 69, 70, 71, 72, 73, 75, 76, 77, 79, 80, 82, 85, 86, 87, 88, 91, 92, 93, 103, 105, 109, 110, 111, 113, 114, 115, 116, 118, 119, 120, 122, 124, 125, 126, 127, 129, 131]

theorem transferred : RawEntry witness split 28505 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28505 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28505 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=28505) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28505+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=28505) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28505 frame ∧
      Highway (fun i => orbit v (28505+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order038
