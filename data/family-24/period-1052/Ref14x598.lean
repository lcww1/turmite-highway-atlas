import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x598 123 0xd00000100200300400500000000000000000000000000100200000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 2115
#last_grid gridRef14x598 runRef14x598

namespace Ref14x598
def rule := Lift.literal 122 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115, 121]
def split : Second.Split 12 := ⟨4,2,0,5,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xd00000100200300400500000000000000000000000000100200000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 123 schedule :=
  Lift.checked (k:=122) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115, 121]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=122) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115, 121]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 123 schedule 2115 (start 20) gridRef14x598 := runRef14x598

theorem grid : Lift.gate 123 13 20 frame split 23755
    (Carrier.stop 123 schedule gridRef14x598) = true := by decide +kernel

theorem entered : Lift.Entry rule 23755 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-12,28,27⟩ 122 20 23755
    (Carrier.stop 123 schedule gridRef14x598) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23755 ≤ 122 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23755 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 121 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 105, 108, 109, 110, 111, 112, 113, 114, 115, 121]

theorem transferred : RawEntry witness split 23755 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23755 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23755 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23755) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23755+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=23755) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 122 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23755 frame ∧
      Highway (fun i => orbit v (23755+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=122) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x598
