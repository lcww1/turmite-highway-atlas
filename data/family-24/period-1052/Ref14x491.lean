import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x491 222 0xd00e00000100000100200000100000100000000000100000100000100000000000000000000100000000000100200300400500000000100000000000000100000000100200300400500600000000100200300400500600700800900000000100000000000100200300000000000100000000100200300000100000000000000100000000000100000100200300000100200300400500000000000100000000000000100000000100200300000000000000100000000100000000000000000000000000100200300400500600700000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 35 "" 16384 19828
#last_grid gridRef14x491 runRef14x491

namespace Ref14x491
def rule := Lift.literal 221 [12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 178, 179, 181, 182, 183, 184, 186, 187, 193, 194, 195, 197, 198, 199, 200, 201, 202, 204, 206, 208, 209, 210, 212, 214, 217, 219]
def split : Second.Split 12 := ⟨6,6,2,3,4,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-8),.south⟩
def schedule := 0xd00e00000100000100200000100000100000000000100000100000100000000000000000000100000000000100200300400500000000100000000000000100000000100200300400500600000000100200300400500600700800900000000100000000000100200300000000000100000000100200300000100000000000000100000000000100000100200300000100200300400500000000000100000000000000100000000100200300000000000000100000000100000000000000000000000000100200300400500600700000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 178, 179, 181, 182, 183, 184, 186, 187, 193, 194, 195, 197, 198, 199, 200, 201, 202, 204, 206, 208, 209, 210, 212, 214, 217, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=221) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 178, 179, 181, 182, 183, 184, 186, 187, 193, 194, 195, 197, 198, 199, 200, 201, 202, 204, 206, 208, 209, 210, 212, 214, 217, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 19828 (start 35) gridRef14x491 := runRef14x491

theorem grid : Lift.gate 222 25 35 frame split 121061
    (Carrier.stop 222 schedule gridRef14x491) = true := by decide +kernel

theorem entered : Lift.Entry rule 121061 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-21,53,50⟩ 221 35 121061
    (Carrier.stop 222 schedule gridRef14x491) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 121061 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 121061 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [12, 26, 40, 54, 68, 81, 82, 83, 84, 92, 93, 94, 95, 96, 97, 98, 99, 101, 102, 104, 105, 106, 107, 111, 112, 114, 115, 116, 117, 119, 120, 121, 127, 131, 133, 134, 135, 137, 138, 139, 140, 142, 146, 147, 149, 150, 151, 155, 156, 157, 159, 160, 170, 171, 178, 179, 181, 182, 183, 184, 186, 187, 193, 194, 195, 197, 198, 199, 200, 201, 202, 204, 206, 208, 209, 210, 212, 214, 217, 219]

theorem transferred : RawEntry witness split 121061 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 121061 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 121061 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=121061) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (121061+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=121061) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 121061 frame ∧
      Highway (fun i => orbit v (121061+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x491
