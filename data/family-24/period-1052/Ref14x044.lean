import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x044 199 0xd00e00000100000000000000000100200000000100000000000100200300400000000100200000000000100200000100200300400500600000100000000000000000000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 5911
#last_grid gridRef14x044 runRef14x044

namespace Ref14x044
def rule := Lift.literal 198 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 155, 156, 157, 158, 159, 161, 168, 171, 172, 173, 176, 177, 182, 183, 184, 186, 187, 190, 191, 192, 193, 194, 196]
def split : Second.Split 12 := ⟨9,7,7,0,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00000100000000000000000100200000000100000000000100200300400000000100200000000000100200000100200300400500600000100000000000000000000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 155, 156, 157, 158, 159, 161, 168, 171, 172, 173, 176, 177, 182, 183, 184, 186, 187, 190, 191, 192, 193, 194, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=198) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 155, 156, 157, 158, 159, 161, 168, 171, 172, 173, 176, 177, 182, 183, 184, 186, 187, 190, 191, 192, 193, 194, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 5911 (start 11) gridRef14x044 := runRef14x044

theorem grid : Lift.gate 199 14 11 frame split 42707
    (Carrier.stop 199 schedule gridRef14x044) = true := by decide +kernel

theorem entered : Lift.Entry rule 42707 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-19,33,30⟩ 198 11 42707
    (Carrier.stop 199 schedule gridRef14x044) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42707 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42707 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 155, 156, 157, 158, 159, 161, 168, 171, 172, 173, 176, 177, 182, 183, 184, 186, 187, 190, 191, 192, 193, 194, 196]

theorem transferred : RawEntry witness split 42707 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42707 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42707 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=42707) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42707+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=42707) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 198 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42707 frame ∧
      Highway (fun i => orbit v (42707+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=198) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x044
