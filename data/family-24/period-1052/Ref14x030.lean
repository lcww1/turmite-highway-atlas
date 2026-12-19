import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x030 222 0xd00e00000100200300400500600000000100000000100000000000000100000000000100200000000100200300000100000100000000100000100200300400500600000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 16036
#last_grid gridRef14x030 runRef14x030

namespace Ref14x030
def rule := Lift.literal 221 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 186, 187, 189, 191, 195, 196, 199, 200, 201, 203, 204, 205, 206, 208, 209, 211, 212, 219]
def split : Second.Split 12 := ⟨0,2,4,9,8,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-24),.south⟩
def schedule := 0xd00e00000100200300400500600000000100000000100000000000000100000000000100200000000100200300000100000100000000100000100200300400500600000100200000100000100000000100000100000000100200300400000100000100200300400000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 186, 187, 189, 191, 195, 196, 199, 200, 201, 203, 204, 205, 206, 208, 209, 211, 212, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=221) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 186, 187, 189, 191, 195, 196, 199, 200, 201, 203, 204, 205, 206, 208, 209, 211, 212, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 16036 (start 22) gridRef14x030 := runRef14x030

theorem grid : Lift.gate 222 16 22 frame split 107033
    (Carrier.stop 222 schedule gridRef14x030) = true := by decide +kernel

theorem entered : Lift.Entry rule 107033 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-28,49,47⟩ 221 22 107033
    (Carrier.stop 222 schedule gridRef14x030) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 107033 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 107033 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 157, 159, 164, 165, 167, 169, 170, 172, 174, 177, 184, 186, 187, 189, 191, 195, 196, 199, 200, 201, 203, 204, 205, 206, 208, 209, 211, 212, 219]

theorem transferred : RawEntry witness split 107033 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 107033 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 107033 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=107033) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (107033+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=107033) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 107033 frame ∧
      Highway (fun i => orbit v (107033+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x030
