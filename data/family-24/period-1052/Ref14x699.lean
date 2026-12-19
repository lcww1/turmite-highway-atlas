import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x699 225 0xd00e00f00000100000100200000100000100200000100200300000100000000000000100200300000000100200000000000000100200000100000100000000100200300400000000100200000100200300000100000100000000100200000000100000000000100000000000000100200300000000100200300400500600700000000100200000000000000000100200000000000100000000100200300000000100200000000000000000000000100000100200000100000000100000100200000100000100000100200300000000000100000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 11042
#last_grid gridRef14x699 runRef14x699

namespace Ref14x699
def rule := Lift.literal 224 [12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 202, 203, 204, 205, 207, 211, 214, 216, 219, 221]
def split : Second.Split 12 := ⟨4,9,10,5,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,20),.west⟩
def schedule := 0xd00e00f00000100000100200000100000100200000100200300000100000000000000100200300000000100200000000000000100200000100000100000000100200300400000000100200000100200300000100000100000000100200000000100000000000100000000000000100200300000000100200300400500600700000000100200000000000000000100200000000000100000000100200300000000100200000000000000000000000100000100200000100000000100000100200000100000100000100200300000000000100000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 202, 203, 204, 205, 207, 211, 214, 216, 219, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=224) (rs:=[12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 202, 203, 204, 205, 207, 211, 214, 216, 219, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 11042 (start 28) gridRef14x699 := runRef14x699

theorem grid : Lift.gate 225 15 28 frame split 75904
    (Carrier.stop 225 schedule gridRef14x699) = true := by decide +kernel

theorem entered : Lift.Entry rule 75904 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-19,43,43⟩ 224 28 75904
    (Carrier.stop 225 schedule gridRef14x699) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75904 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75904 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 202, 203, 204, 205, 207, 211, 214, 216, 219, 221]

theorem transferred : RawEntry witness split 75904 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75904 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75904 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=75904) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75904+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=75904) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75904 frame ∧
      Highway (fun i => orbit v (75904+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x699
