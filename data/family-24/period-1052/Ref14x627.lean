import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x627 238 0xd00e00000000000000100000000000100200300000100000000000000100000000000100200000000000000000100000100200000100200000100200300400500600000100200300000000100000100200300400000100000100200300000000100200300000000000000000000000000000100000100000100200300000000000000100200300400000100000000000100000000000100200300400500600000100200300400000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 25 "" 16384 17330
#last_grid gridRef14x627 runRef14x627

namespace Ref14x627
def rule := Lift.literal 237 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 174, 175, 179, 181, 186, 188, 189, 193, 200, 203, 206, 208, 209, 210, 211, 212, 215, 216, 217, 219, 220, 221, 222, 224, 228, 229, 230, 232, 233, 234, 235]
def split : Second.Split 12 := ⟨5,6,9,4,4,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xd00e00000000000000100000000000100200300000100000000000000100000000000100200000000000000000100000100200000100200000100200300400500600000100200300000000100000100200300400000100000100200300000000100200300000000000000000000000000000100000100000100200300000000000000100200300400000100000000000100000000000100200300400500600000100200300400000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 174, 175, 179, 181, 186, 188, 189, 193, 200, 203, 206, 208, 209, 210, 211, 212, 215, 216, 217, 219, 220, 221, 222, 224, 228, 229, 230, 232, 233, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=237) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 174, 175, 179, 181, 186, 188, 189, 193, 200, 203, 206, 208, 209, 210, 211, 212, 215, 216, 217, 219, 220, 221, 222, 224, 228, 229, 230, 232, 233, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 17330 (start 25) gridRef14x627 := runRef14x627

theorem grid : Lift.gate 238 13 25 frame split 99457
    (Carrier.stop 238 schedule gridRef14x627) = true := by decide +kernel

theorem entered : Lift.Entry rule 99457 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-15,51,42⟩ 237 25 99457
    (Carrier.stop 238 schedule gridRef14x627) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 99457 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 99457 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 138, 139, 140, 142, 143, 144, 146, 151, 152, 153, 154, 158, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 174, 175, 179, 181, 186, 188, 189, 193, 200, 203, 206, 208, 209, 210, 211, 212, 215, 216, 217, 219, 220, 221, 222, 224, 228, 229, 230, 232, 233, 234, 235]

theorem transferred : RawEntry witness split 99457 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 99457 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 99457 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=99457) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (99457+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=99457) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 99457 frame ∧
      Highway (fun i => orbit v (99457+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x627
