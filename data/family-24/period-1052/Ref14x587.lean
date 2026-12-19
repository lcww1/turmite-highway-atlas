import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x587 240 0xd00000000000100200000100000100200300400000000100000000000100200000000000100200000000100000000000100200300400000000100200300000000100200000000000000100200000100000100000000100200300400000000100200000100200300000100000100000000100200000000100000000000100000000000000100200300000000100200300400500600700000000100200000000000000000100200000000000100000000100200300000000100200000000000000000000000100000100200000100000000100000100200000100000100000100200300000000000100000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 14766
#last_grid gridRef14x587 runRef14x587

namespace Ref14x587
def rule := Lift.literal 239 [12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 202, 203, 208, 209, 210, 212, 213, 216, 217, 218, 221, 222, 223, 225, 226, 231, 233, 236, 237, 238]
def split : Second.Split 12 := ⟨5,9,10,4,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,20),.west⟩
def schedule := 0xd00000000000100200000100000100200300400000000100000000000100200000000000100200000000100000000000100200300400000000100200300000000100200000000000000100200000100000100000000100200300400000000100200000100200300000100000100000000100200000000100000000000100000000000000100200300000000100200300400500600700000000100200000000000000000100200000000000100000000100200300000000100200000000000000000000000100000100200000100000000100000100200000100000100000100200300000000000100000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 202, 203, 208, 209, 210, 212, 213, 216, 217, 218, 221, 222, 223, 225, 226, 231, 233, 236, 237, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=239) (rs:=[12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 202, 203, 208, 209, 210, 212, 213, 216, 217, 218, 221, 222, 223, 225, 226, 231, 233, 236, 237, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 14766 (start 28) gridRef14x587 := runRef14x587

theorem grid : Lift.gate 240 15 28 frame split 87636
    (Carrier.stop 240 schedule gridRef14x587) = true := by decide +kernel

theorem entered : Lift.Entry rule 87636 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-21,43,45⟩ 239 28 87636
    (Carrier.stop 240 schedule gridRef14x587) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 87636 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 87636 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 202, 203, 208, 209, 210, 212, 213, 216, 217, 218, 221, 222, 223, 225, 226, 231, 233, 236, 237, 238]

theorem transferred : RawEntry witness split 87636 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 87636 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 87636 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=87636) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (87636+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=87636) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 87636 frame ∧
      Highway (fun i => orbit v (87636+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x587
