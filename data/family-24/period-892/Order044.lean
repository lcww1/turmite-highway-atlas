import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder044 127 0xb00c00000100000100000000000100000000100000000100000100200300400500600700800900a00b00000000100000000100200000100000100000000100000100200300000000000100200300000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a 14 "" 16384 2701
#last_grid gridOrder044 runOrder044

namespace Order044
def rule := Lift.literal 126 [10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 110, 112, 113, 115, 116, 118, 119, 120, 122, 124]
def split : Second.Split 10 := ⟨7,4,10,0,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xb00c00000100000100000000000100000000100000000100000100200300400500600700800900a00b00000000100000000100200000100000100000000100000100200300000000000100200300000100200300000000100200300400500600700800900a00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a00b00000100200300400500600700800900a

theorem valid : Carrier.Law rule 127 schedule :=
  Lift.checked (k:=126) (rs:=[10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 110, 112, 113, 115, 116, 118, 119, 120, 122, 124]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 10 rule :=
  Lift.compatible (k:=126) (rs:=[10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 110, 112, 113, 115, 116, 118, 119, 120, 122, 124]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 127 schedule 2701 (start 14) gridOrder044 := runOrder044

theorem grid : Lift.gate 127 14 14 frame split 24563
    (Carrier.stop 127 schedule gridOrder044) = true := by decide +kernel

theorem entered : Lift.Entry rule 24563 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-13,27,29⟩ 126 14 24563
    (Carrier.stop 127 schedule gridOrder044) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24563 ≤ 126 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24563 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 124 [10, 22, 34, 46, 58, 69, 70, 74, 78, 79, 80, 84, 86, 87, 89, 91, 94, 95, 97, 98, 110, 112, 113, 115, 116, 118, 119, 120, 122, 124]

theorem transferred : RawEntry witness split 24563 frame ∧ Lift.Compatible 10 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24563 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24563 (Lift.period 10) = turns split :=
  Lift.order (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24563) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24563+i)) 892 (-2,-2) :=
  Lift.carried (m:=10) (d:=split) (F:=frame) (w:=witness) (T:=24563) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 126 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24563 frame ∧
      Highway (fun i => orbit v (24563+i)) (Lift.period 10) (twice frame.unit) :=
  Completion.every (B:=126) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order044
