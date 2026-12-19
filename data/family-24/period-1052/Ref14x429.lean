import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x429 179 0xd00e00f01001100000100200000100200300000000100200300000000100200000100000000100200300400000100000100000000000000000000100200300400500000000100000000100200000000100000000100200300400000000000000100000100000000000000000100000000000000000100000100200000000000100000100200300000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 9166
#last_grid gridRef14x429 runRef14x429

namespace Ref14x429
def rule := Lift.literal 178 [12, 26, 40, 54, 68, 81, 82, 86, 88, 92, 94, 95, 96, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 123, 124, 126, 127, 130, 131, 133, 134, 140, 141, 142, 143, 144, 145, 147, 149, 154, 155, 157, 160, 161, 165, 166, 170, 173]
def split : Second.Split 12 := ⟨3,0,0,6,10,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(16,19),.north⟩
def schedule := 0xd00e00f01001100000100200000100200300000000100200300000000100200000100000000100200300400000100000100000000000000000000100200300400500000000100000000100200000000100000000100200300400000000000000100000100000000000000000100000000000000000100000100200000000000100000100200300000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 92, 94, 95, 96, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 123, 124, 126, 127, 130, 131, 133, 134, 140, 141, 142, 143, 144, 145, 147, 149, 154, 155, 157, 160, 161, 165, 166, 170, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=178) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 92, 94, 95, 96, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 123, 124, 126, 127, 130, 131, 133, 134, 140, 141, 142, 143, 144, 145, 147, 149, 154, 155, 157, 160, 161, 165, 166, 170, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 9166 (start 19) gridRef14x429 := runRef14x429

theorem grid : Lift.gate 179 14 19 frame split 62615
    (Carrier.stop 179 schedule gridRef14x429) = true := by decide +kernel

theorem entered : Lift.Entry rule 62615 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,35,40⟩ 178 19 62615
    (Carrier.stop 179 schedule gridRef14x429) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62615 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62615 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 173 [12, 26, 40, 54, 68, 81, 82, 86, 88, 92, 94, 95, 96, 99, 101, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 115, 116, 117, 118, 123, 124, 126, 127, 130, 131, 133, 134, 140, 141, 142, 143, 144, 145, 147, 149, 154, 155, 157, 160, 161, 165, 166, 170, 173]

theorem transferred : RawEntry witness split 62615 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62615 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62615 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=62615) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62615+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=62615) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62615 frame ∧
      Highway (fun i => orbit v (62615+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x429
