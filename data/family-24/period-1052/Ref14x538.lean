import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x538 223 0xd00e00000100000000000000100000100200300400500600700000000000100200000000100000100200300400000000000000100000000000100000000000000100200300000000100000100200300000000100200000000000100200000100000100000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 18 "" 16384 7556
#last_grid gridRef14x538 runRef14x538

namespace Ref14x538
def rule := Lift.literal 222 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 158, 160, 163, 164, 165, 168, 169, 173, 175, 176, 180, 181, 182, 183, 185, 186, 187, 189, 190, 191, 192, 197, 199, 200, 203, 204, 205, 213, 215, 216, 217, 218, 220]
def split : Second.Split 12 := ⟨3,8,5,6,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xd00e00000100000000000000100000100200300400500600700000000000100200000000100000100200300400000000000000100000000000100000000000000100200300000000100000100200300000000100200000000000100200000100000100000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 223 schedule :=
  Lift.checked (k:=222) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 158, 160, 163, 164, 165, 168, 169, 173, 175, 176, 180, 181, 182, 183, 185, 186, 187, 189, 190, 191, 192, 197, 199, 200, 203, 204, 205, 213, 215, 216, 217, 218, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=222) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 158, 160, 163, 164, 165, 168, 169, 173, 175, 176, 180, 181, 182, 183, 185, 186, 187, 189, 190, 191, 192, 197, 199, 200, 203, 204, 205, 213, 215, 216, 217, 218, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 223 schedule 7556 (start 18) gridRef14x538 := runRef14x538

theorem grid : Lift.gate 223 14 18 frame split 53801
    (Carrier.stop 223 schedule gridRef14x538) = true := by decide +kernel

theorem entered : Lift.Entry rule 53801 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-20,36,38⟩ 222 18 53801
    (Carrier.stop 223 schedule gridRef14x538) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 53801 ≤ 222 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 53801 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 158, 160, 163, 164, 165, 168, 169, 173, 175, 176, 180, 181, 182, 183, 185, 186, 187, 189, 190, 191, 192, 197, 199, 200, 203, 204, 205, 213, 215, 216, 217, 218, 220]

theorem transferred : RawEntry witness split 53801 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 53801 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 53801 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=53801) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (53801+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=53801) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 222 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 53801 frame ∧
      Highway (fun i => orbit v (53801+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=222) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x538
