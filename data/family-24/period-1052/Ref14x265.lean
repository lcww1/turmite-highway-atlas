import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x265 199 0xd00000100000100000100000000000000000000000000100000000000100200300400500600700000100200300400000000100000100000100200300000000100200300400000100200000100200000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 5612
#last_grid gridRef14x265 runRef14x265

namespace Ref14x265
def rule := Lift.literal 198 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 149, 152, 157, 158, 162, 164, 166, 167, 172, 180, 181, 182, 184, 185, 186, 187, 188, 189, 190, 191, 193, 195, 197]
def split : Second.Split 12 := ⟨1,9,5,8,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00000100000100000100000000000000000000000000100000000000100200300400500600700000100200300400000000100000100000100200300000000100200300400000100200000100200000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 199 schedule :=
  Lift.checked (k:=198) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 149, 152, 157, 158, 162, 164, 166, 167, 172, 180, 181, 182, 184, 185, 186, 187, 188, 189, 190, 191, 193, 195, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=198) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 149, 152, 157, 158, 162, 164, 166, 167, 172, 180, 181, 182, 184, 185, 186, 187, 188, 189, 190, 191, 193, 195, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 199 schedule 5612 (start 16) gridRef14x265 := runRef14x265

theorem grid : Lift.gate 199 13 16 frame split 39173
    (Carrier.stop 199 schedule gridRef14x265) = true := by decide +kernel

theorem entered : Lift.Entry rule 39173 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-19,33,30⟩ 198 16 39173
    (Carrier.stop 199 schedule gridRef14x265) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39173 ≤ 198 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39173 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 197 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 149, 152, 157, 158, 162, 164, 166, 167, 172, 180, 181, 182, 184, 185, 186, 187, 188, 189, 190, 191, 193, 195, 197]

theorem transferred : RawEntry witness split 39173 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39173 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39173 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39173) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39173+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=39173) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 198 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39173 frame ∧
      Highway (fun i => orbit v (39173+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=198) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x265
