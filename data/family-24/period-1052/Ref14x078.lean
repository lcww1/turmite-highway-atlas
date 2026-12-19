import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x078 147 0xd00000100200000100200000100000100200300400500600700800900000100000100000100200000000100200300400000000000100000100000000100200300000000000000100200000000100200300400000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1697
#last_grid gridRef14x078 runRef14x078

namespace Ref14x078
def rule := Lift.literal 146 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 119, 120, 123, 125, 127, 137, 139, 142, 145]
def split : Second.Split 12 := ⟨9,4,12,0,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000100200000100200000100000100200300400500600700800900000100000100000100200000000100200300400000000000100000100000000100200300000000000000100200000000100200300400000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 147 schedule :=
  Lift.checked (k:=146) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 119, 120, 123, 125, 127, 137, 139, 142, 145]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=146) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 119, 120, 123, 125, 127, 137, 139, 142, 145]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 147 schedule 1697 (start 11) gridRef14x078 := runRef14x078

theorem grid : Lift.gate 147 13 11 frame split 18987
    (Carrier.stop 147 schedule gridRef14x078) = true := by decide +kernel

theorem entered : Lift.Entry rule 18987 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,26⟩ 146 11 18987
    (Carrier.stop 147 schedule gridRef14x078) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18987 ≤ 146 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18987 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 145 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 96, 97, 100, 101, 102, 103, 107, 108, 110, 112, 113, 114, 119, 120, 123, 125, 127, 137, 139, 142, 145]

theorem transferred : RawEntry witness split 18987 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18987 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18987 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=18987) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18987+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=18987) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 146 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18987 frame ∧
      Highway (fun i => orbit v (18987+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=146) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x078
