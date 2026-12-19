import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x345 188 0xd00e00f01001101200000100000100200000000000100200000100000100000000100000000100200000000000100000000000000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 5319
#last_grid gridRef14x345 runRef14x345

namespace Ref14x345
def rule := Lift.literal 187 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 160, 163, 164, 166, 167, 169, 171, 174, 175, 176, 179, 181]
def split : Second.Split 12 := ⟨2,4,7,7,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00e00f01001101200000100000100200000000000100200000100000100000000100000000100200000000000100000000000000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 160, 163, 164, 166, 167, 169, 171, 174, 175, 176, 179, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=187) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 160, 163, 164, 166, 167, 169, 171, 174, 175, 176, 179, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 5319 (start 21) gridRef14x345 := runRef14x345

theorem grid : Lift.gate 188 13 21 frame split 42391
    (Carrier.stop 188 schedule gridRef14x345) = true := by decide +kernel

theorem entered : Lift.Entry rule 42391 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-20,36,33⟩ 187 21 42391
    (Carrier.stop 188 schedule gridRef14x345) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42391 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42391 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 154, 155, 156, 158, 159, 160, 163, 164, 166, 167, 169, 171, 174, 175, 176, 179, 181]

theorem transferred : RawEntry witness split 42391 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42391 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42391 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=42391) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42391+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=42391) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 187 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42391 frame ∧
      Highway (fun i => orbit v (42391+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=187) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x345
