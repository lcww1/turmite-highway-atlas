import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x171 115 0xd00000000100200000100200300000000000000100000100200000000000000000100000100200000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 14 "" 16384 1241
#last_grid gridRef14x171 runRef14x171

namespace Ref14x171
def rule := Lift.literal 114 [12, 26, 40, 54, 68, 81, 82, 86, 88, 91, 93, 94, 95, 96, 97, 100, 102, 103, 104, 105, 109, 112, 113]
def split : Second.Split 12 := ⟨1,2,2,8,8,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xd00000000100200000100200300000000000000100000100200000000000000000100000100200000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 115 schedule :=
  Lift.checked (k:=114) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 91, 93, 94, 95, 96, 97, 100, 102, 103, 104, 105, 109, 112, 113]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=114) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 91, 93, 94, 95, 96, 97, 100, 102, 103, 104, 105, 109, 112, 113]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 115 schedule 1241 (start 14) gridRef14x171 := runRef14x171

theorem grid : Lift.gate 115 13 14 frame split 16675
    (Carrier.stop 115 schedule gridRef14x171) = true := by decide +kernel

theorem entered : Lift.Entry rule 16675 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-12,22,25⟩ 114 14 16675
    (Carrier.stop 115 schedule gridRef14x171) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 16675 ≤ 114 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 16675 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 113 [12, 26, 40, 54, 68, 81, 82, 86, 88, 91, 93, 94, 95, 96, 97, 100, 102, 103, 104, 105, 109, 112, 113]

theorem transferred : RawEntry witness split 16675 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 16675 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 16675 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=16675) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (16675+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=16675) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 114 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 16675 frame ∧
      Highway (fun i => orbit v (16675+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=114) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x171
