import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x327 159 0xd00e00f00000000100000100200000100200000100000000000100000000000100000000100000100000100200300400000100000000000000100000000000000100000000100200300000100000100000000000100200300400500000100000100200300000100000100000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 7502
#last_grid gridRef14x327 runRef14x327

namespace Ref14x327
def rule := Lift.literal 158 [12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 131, 133, 135, 136, 138, 139, 140, 142, 143, 144, 146, 149, 152, 154, 155]
def split : Second.Split 12 := ⟨2,3,2,7,7,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(37,-5),.east⟩
def schedule := 0xd00e00f00000000100000100200000100200000100000000000100000000000100000000100000100000100200300400000100000000000000100000000000000100000000100200300000100000100000000000100200300400500000100000100200300000100000100000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 159 schedule :=
  Lift.checked (k:=158) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 131, 133, 135, 136, 138, 139, 140, 142, 143, 144, 146, 149, 152, 154, 155]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=158) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 131, 133, 135, 136, 138, 139, 140, 142, 143, 144, 146, 149, 152, 154, 155]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 159 schedule 7502 (start 20) gridRef14x327 := runRef14x327

theorem grid : Lift.gate 159 29 20 frame split 76874
    (Carrier.stop 159 schedule gridRef14x327) = true := by decide +kernel

theorem entered : Lift.Entry rule 76874 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-22,57,38⟩ 158 20 76874
    (Carrier.stop 159 schedule gridRef14x327) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 76874 ≤ 158 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 76874 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 155 [12, 26, 40, 54, 68, 81, 83, 85, 87, 89, 91, 95, 97, 103, 104, 105, 107, 109, 113, 114, 116, 117, 118, 119, 121, 122, 123, 124, 126, 131, 133, 135, 136, 138, 139, 140, 142, 143, 144, 146, 149, 152, 154, 155]

theorem transferred : RawEntry witness split 76874 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 76874 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 76874 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=76874) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (76874+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=76874) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 158 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 76874 frame ∧
      Highway (fun i => orbit v (76874+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=158) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x327
