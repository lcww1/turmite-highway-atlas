import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x360 226 0xd00e00f01000000100200300400000100200000000000100200000100200000000000100200000100200300400500600000100200300000000100000100200300400000100000100200300000000100200300000000000000000000000000000100000100000100200300000000000000100200300400000100000000000100000000000100200300400500600000100200300400000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 13674
#last_grid gridRef14x360 runRef14x360

namespace Ref14x360
def rule := Lift.literal 225 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 174, 175, 179, 181, 186, 188, 189, 193, 200, 203, 204, 205, 208, 211, 212, 213, 216, 221]
def split : Second.Split 12 := ⟨2,5,9,7,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xd00e00f01000000100200300400000100200000000000100200000100200000000000100200000100200300400500600000100200300000000100000100200300400000100000100200300000000100200300000000000000000000000000000100000100000100200300000000000000100200300400000100000000000100000000000100200300400500600000100200300400000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 174, 175, 179, 181, 186, 188, 189, 193, 200, 203, 204, 205, 208, 211, 212, 213, 216, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=225) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 174, 175, 179, 181, 186, 188, 189, 193, 200, 203, 204, 205, 208, 211, 212, 213, 216, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 13674 (start 28) gridRef14x360 := runRef14x360

theorem grid : Lift.gate 226 15 28 frame split 87993
    (Carrier.stop 226 schedule gridRef14x360) = true := by decide +kernel

theorem entered : Lift.Entry rule 87993 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-17,48,42⟩ 225 28 87993
    (Carrier.stop 226 schedule gridRef14x360) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87993 ≤ 225 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87993 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 174, 175, 179, 181, 186, 188, 189, 193, 200, 203, 204, 205, 208, 211, 212, 213, 216, 221]

theorem transferred : RawEntry witness split 87993 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87993 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87993 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=87993) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87993+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=87993) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 225 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87993 frame ∧
      Highway (fun i => orbit v (87993+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=225) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x360
