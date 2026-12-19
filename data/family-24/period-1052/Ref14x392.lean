import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x392 158 0xd00e00000100000100200000100200300400500000100000100200000000000000000100000000100200300400500000100000000000000100000000000000100000000100200300000100000100000000000100200300400500000100000100200300000100000100000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 7682
#last_grid gridRef14x392 runRef14x392

namespace Ref14x392
def rule := Lift.literal 157 [12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 132, 133, 135, 136, 137, 138, 139, 142, 144, 150, 153, 155]
def split : Second.Split 12 := ⟨2,8,2,7,2,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(39,-7),.east⟩
def schedule := 0xd00e00000100000100200000100200300400500000100000100200000000000000000100000000100200300400500000100000000000000100000000000000100000000100200300000100000100000000000100200300400500000100000100200300000100000100000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 158 schedule :=
  Lift.checked (k:=157) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 132, 133, 135, 136, 137, 138, 139, 142, 144, 150, 153, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=157) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 132, 133, 135, 136, 137, 138, 139, 142, 144, 150, 153, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 158 schedule 7682 (start 19) gridRef14x392 := runRef14x392

theorem grid : Lift.gate 158 30 19 frame split 80094
    (Carrier.stop 158 schedule gridRef14x392) = true := by decide +kernel

theorem entered : Lift.Entry rule 80094 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-25,56,41⟩ 157 19 80094
    (Carrier.stop 158 schedule gridRef14x392) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80094 ≤ 157 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80094 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 132, 133, 135, 136, 137, 138, 139, 142, 144, 150, 153, 155]

theorem transferred : RawEntry witness split 80094 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80094 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80094 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=80094) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80094+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=80094) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 157 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 80094 frame ∧
      Highway (fun i => orbit v (80094+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=157) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x392
