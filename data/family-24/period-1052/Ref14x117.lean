import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x117 165 0xd00000100000000100000100200000100000100000000100000100200000000100000100200000000000100000000100200300400500600000100200300000100200300400000100000100000100200000100200300400500000100000000100200000100200000000000000100000000100200300000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 1651
#last_grid gridRef14x117 runRef14x117

namespace Ref14x117
def rule := Lift.literal 164 [12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 90, 91, 93, 94, 95, 96, 99, 102, 103, 105, 111, 114, 116, 118, 123, 127, 134, 135, 137, 138, 139, 142, 144, 145, 148, 150, 151, 153, 155, 158, 160, 161, 163]
def split : Second.Split 12 := ⟨9,1,12,0,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,2),.north⟩
def schedule := 0xd00000100000000100000100200000100000100000000100000100200000000100000100200000000000100000000100200300400500600000100200300000100200300400000100000100000100200000100200300400500000100000000100200000100200000000000000100000000100200300000000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 90, 91, 93, 94, 95, 96, 99, 102, 103, 105, 111, 114, 116, 118, 123, 127, 134, 135, 137, 138, 139, 142, 144, 145, 148, 150, 151, 153, 155, 158, 160, 161, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=164) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 90, 91, 93, 94, 95, 96, 99, 102, 103, 105, 111, 114, 116, 118, 123, 127, 134, 135, 137, 138, 139, 142, 144, 145, 148, 150, 151, 153, 155, 158, 160, 161, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 1651 (start 11) gridRef14x117 := runRef14x117

theorem grid : Lift.gate 165 16 11 frame split 18241
    (Carrier.stop 165 schedule gridRef14x117) = true := by decide +kernel

theorem entered : Lift.Entry rule 18241 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,23,25⟩ 164 11 18241
    (Carrier.stop 165 schedule gridRef14x117) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 18241 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 18241 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [12, 26, 40, 54, 68, 81, 82, 84, 85, 86, 90, 91, 93, 94, 95, 96, 99, 102, 103, 105, 111, 114, 116, 118, 123, 127, 134, 135, 137, 138, 139, 142, 144, 145, 148, 150, 151, 153, 155, 158, 160, 161, 163]

theorem transferred : RawEntry witness split 18241 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 18241 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 18241 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=18241) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (18241+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=18241) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 18241 frame ∧
      Highway (fun i => orbit v (18241+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x117
