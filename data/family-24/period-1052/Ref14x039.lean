import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x039 155 0xd00e00000000000100200000000000100000100200000100000100200300400500000000000000100200000000000000000000000100200300400500000000000100200300000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1937
#last_grid gridRef14x039 runRef14x039

namespace Ref14x039
def rule := Lift.literal 154 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 120, 121, 122, 123, 124, 125, 126, 129, 130, 131, 132, 138, 140, 143, 145, 146, 147, 150, 151, 152]
def split : Second.Split 12 := ⟨9,7,12,0,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00000000000100200000000000100000100200000100000100200300400500000000000000100200000000000000000000000100200300400500000000000100200300000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 120, 121, 122, 123, 124, 125, 126, 129, 130, 131, 132, 138, 140, 143, 145, 146, 147, 150, 151, 152]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=154) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 120, 121, 122, 123, 124, 125, 126, 129, 130, 131, 132, 138, 140, 143, 145, 146, 147, 150, 151, 152]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 1937 (start 11) gridRef14x039 := runRef14x039

theorem grid : Lift.gate 155 13 11 frame split 20235
    (Carrier.stop 155 schedule gridRef14x039) = true := by decide +kernel

theorem entered : Lift.Entry rule 20235 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,26⟩ 154 11 20235
    (Carrier.stop 155 schedule gridRef14x039) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20235 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20235 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 152 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 120, 121, 122, 123, 124, 125, 126, 129, 130, 131, 132, 138, 140, 143, 145, 146, 147, 150, 151, 152]

theorem transferred : RawEntry witness split 20235 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20235 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20235 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20235) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20235+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=20235) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20235 frame ∧
      Highway (fun i => orbit v (20235+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x039
