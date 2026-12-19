import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x623 133 0xd00e00f01000000100000100200300000000100200300400000100000000000100200300000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1209
#last_grid gridRef14x623 runRef14x623

namespace Ref14x623
def rule := Lift.literal 132 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 116, 121, 122, 126, 128]
def split : Second.Split 12 := ⟨4,3,12,5,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00f01000000100000100200300000000100200300400000100000000000100200300000100200000100200300000100000000000100000100200300400500600700800000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 133 schedule :=
  Lift.checked (k:=132) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 116, 121, 122, 126, 128]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=132) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 116, 121, 122, 126, 128]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 133 schedule 1209 (start 11) gridRef14x623 := runRef14x623

theorem grid : Lift.gate 133 13 11 frame split 14731
    (Carrier.stop 133 schedule gridRef14x623) = true := by decide +kernel

theorem entered : Lift.Entry rule 14731 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,21,24⟩ 132 11 14731
    (Carrier.stop 133 schedule gridRef14x623) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 14731 ≤ 132 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 14731 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 128 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 95, 97, 98, 99, 101, 105, 108, 112, 113, 114, 116, 121, 122, 126, 128]

theorem transferred : RawEntry witness split 14731 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 14731 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 14731 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=14731) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (14731+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=14731) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 132 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 14731 frame ∧
      Highway (fun i => orbit v (14731+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=132) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x623
