import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x635 168 0xd00e00f00000100000100000100000000000100200300400000000100200300400500600700800900000000100200000000100200000100000000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 11 "" 16384 3784
#last_grid gridRef14x635 runRef14x635

namespace Ref14x635
def rule := Lift.literal 167 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 132, 135, 136, 139, 140, 150, 151, 156, 157, 158, 160, 162, 164]
def split : Second.Split 12 := ⟨5,6,1,4,4,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-19),.east⟩
def schedule := 0xd00e00f00000100000100000100000000000100200300400000000100200300400500600700800900000000100200000000100200000100000000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 168 schedule :=
  Lift.checked (k:=167) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 132, 135, 136, 139, 140, 150, 151, 156, 157, 158, 160, 162, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=167) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 132, 135, 136, 139, 140, 150, 151, 156, 157, 158, 160, 162, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 168 schedule 3784 (start 11) gridRef14x635 := runRef14x635

theorem grid : Lift.gate 168 15 11 frame split 34562
    (Carrier.stop 168 schedule gridRef14x635) = true := by decide +kernel

theorem entered : Lift.Entry rule 34562 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-22,31,30⟩ 167 11 34562
    (Carrier.stop 168 schedule gridRef14x635) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34562 ≤ 167 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34562 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 132, 135, 136, 139, 140, 150, 151, 156, 157, 158, 160, 162, 164]

theorem transferred : RawEntry witness split 34562 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34562 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34562 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34562) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34562+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34562) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 167 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34562 frame ∧
      Highway (fun i => orbit v (34562+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=167) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x635
