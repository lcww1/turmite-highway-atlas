import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x165 202 0xd00e00f00000000100200000000100000100200300400500000100000100000000000100000100000000000000100200000000100000000000100000000000000100000100200000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 4856
#last_grid gridRef14x165 runRef14x165

namespace Ref14x165
def rule := Lift.literal 201 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 191, 193, 194, 197, 198]
def split : Second.Split 12 := ⟨1,1,9,8,9,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00e00f00000000100200000000100000100200300400500000100000100000000000100000100000000000000100200000000100000000000100000000000000100000100200000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 191, 193, 194, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=201) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 191, 193, 194, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 4856 (start 17) gridRef14x165 := runRef14x165

theorem grid : Lift.gate 202 13 17 frame split 38053
    (Carrier.stop 202 schedule gridRef14x165) = true := by decide +kernel

theorem entered : Lift.Entry rule 38053 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,34,31⟩ 201 17 38053
    (Carrier.stop 202 schedule gridRef14x165) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38053 ≤ 201 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38053 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 191, 193, 194, 197, 198]

theorem transferred : RawEntry witness split 38053 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38053 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38053 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38053) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38053+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=38053) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 201 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38053 frame ∧
      Highway (fun i => orbit v (38053+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=201) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x165
