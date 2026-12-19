import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x690 170 0xd00e00000000100200300000000000000000100000000000100200000000100000000100200000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 3716
#last_grid gridRef14x690 runRef14x690

namespace Ref14x690
def rule := Lift.literal 169 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 148, 150, 151, 154, 155, 156, 158, 159, 160, 161, 162, 166, 167]
def split : Second.Split 12 := ⟨4,9,1,5,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xd00e00000000100200300000000000000000100000000000100200000000100000000100200000100200000000000100200300000100000000100200000100000000100200300000100200000100200000000100200300000000100000100000000100200300000000100000100200000000000000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 170 schedule :=
  Lift.checked (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 148, 150, 151, 154, 155, 156, 158, 159, 160, 161, 162, 166, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=169) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 148, 150, 151, 154, 155, 156, 158, 159, 160, 161, 162, 166, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 170 schedule 3716 (start 16) gridRef14x690 := runRef14x690

theorem grid : Lift.gate 170 20 16 frame split 43090
    (Carrier.stop 170 schedule gridRef14x690) = true := by decide +kernel

theorem entered : Lift.Entry rule 43090 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-15,33,38⟩ 169 16 43090
    (Carrier.stop 170 schedule gridRef14x690) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43090 ≤ 169 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43090 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [12, 26, 40, 54, 68, 81, 82, 84, 92, 93, 94, 95, 98, 100, 101, 105, 106, 108, 110, 111, 115, 116, 119, 122, 126, 127, 129, 132, 133, 135, 139, 140, 141, 144, 147, 148, 150, 151, 154, 155, 156, 158, 159, 160, 161, 162, 166, 167]

theorem transferred : RawEntry witness split 43090 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43090 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43090 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=43090) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43090+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=43090) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 169 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43090 frame ∧
      Highway (fun i => orbit v (43090+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=169) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x690
