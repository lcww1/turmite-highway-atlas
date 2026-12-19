import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x142 134 0xd00000100200000100200300000000100200300000100000100200300000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 2303
#last_grid gridRef14x142 runRef14x142

namespace Ref14x142
def rule := Lift.literal 133 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 113, 114, 118, 120, 124, 125, 129, 132]
def split : Second.Split 12 := ⟨0,10,12,9,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00000100200000100200300000000100200300000100000100200300000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 113, 114, 118, 120, 124, 125, 129, 132]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=133) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 113, 114, 118, 120, 124, 125, 129, 132]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 2303 (start 11) gridRef14x142 := runRef14x142

theorem grid : Lift.gate 134 13 11 frame split 28631
    (Carrier.stop 134 schedule gridRef14x142) = true := by decide +kernel

theorem entered : Lift.Entry rule 28631 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-20,28,32⟩ 133 11 28631
    (Carrier.stop 134 schedule gridRef14x142) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28631 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28631 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 132 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 94, 100, 102, 109, 111, 113, 114, 118, 120, 124, 125, 129, 132]

theorem transferred : RawEntry witness split 28631 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28631 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28631 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=28631) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28631+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=28631) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28631 frame ∧
      Highway (fun i => orbit v (28631+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x142
