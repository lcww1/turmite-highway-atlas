import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x114 149 0xd00e00000100000000100000000000000100200300400000100200300000000100000100000100000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 2770
#last_grid gridRef14x114 runRef14x114

namespace Ref14x114
def rule := Lift.literal 148 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 124, 126, 128, 129, 133, 138, 139, 140, 141, 143, 144, 146]
def split : Second.Split 12 := ⟨0,8,10,9,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xd00e00000100000000100000000000000100200300400000100200300000000100000100000100000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 149 schedule :=
  Lift.checked (k:=148) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 124, 126, 128, 129, 133, 138, 139, 140, 141, 143, 144, 146]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=148) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 124, 126, 128, 129, 133, 138, 139, 140, 141, 143, 144, 146]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 149 schedule 2770 (start 15) gridRef14x114 := runRef14x114

theorem grid : Lift.gate 149 13 15 frame split 23829
    (Carrier.stop 149 schedule gridRef14x114) = true := by decide +kernel

theorem entered : Lift.Entry rule 23829 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-13,23,30⟩ 148 15 23829
    (Carrier.stop 149 schedule gridRef14x114) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23829 ≤ 148 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23829 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 146 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 124, 126, 128, 129, 133, 138, 139, 140, 141, 143, 144, 146]

theorem transferred : RawEntry witness split 23829 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23829 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23829 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23829) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23829+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23829) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 148 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23829 frame ∧
      Highway (fun i => orbit v (23829+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=148) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x114
