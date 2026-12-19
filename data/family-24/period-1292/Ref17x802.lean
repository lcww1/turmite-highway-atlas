import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x802 245 0x1001101201300000000100200300000000000000100000000100200000000100000100000100000100200300400500000000000100000100000000000000100200000000000000000100200300400000100200000000100000100200000100000000000000100200000100000100200000100000000000100000100200000100000000100000000000000100200300400500000100000000000000100200000000000100000100000100200000000100200000000100000000000100000100000100000000000000000100000000000100000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 28 "" 16384 28314
#last_grid gridRef17x802 runRef17x802

namespace Ref17x802
def rule := Lift.literal 244 [15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 183, 186, 188, 189, 192, 197, 198, 199, 200, 201, 204, 205, 206, 207, 209, 211, 212, 213, 219, 221, 223, 225, 226, 229, 230, 232, 233, 234, 235, 239, 240]
def split : Second.Split 15 := ⟨3,8,2,9,5,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-24),.south⟩
def schedule := 0x1001101201300000000100200300000000000000100000000100200000000100000100000100000100200300400500000000000100000100000000000000100200000000000000000100200300400000100200000000100000100200000100000000000000100200000100000100200000100000000000100000100200000100000000100000000000000100200300400500000100000000000000100200000000000100000100000100200000000100200000000100000000000100000100000100000000000000000100000000000100000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 245 schedule :=
  Lift.checked (k:=244) (rs:=[15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 183, 186, 188, 189, 192, 197, 198, 199, 200, 201, 204, 205, 206, 207, 209, 211, 212, 213, 219, 221, 223, 225, 226, 229, 230, 232, 233, 234, 235, 239, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=244) (rs:=[15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 183, 186, 188, 189, 192, 197, 198, 199, 200, 201, 204, 205, 206, 207, 209, 211, 212, 213, 219, 221, 223, 225, 226, 229, 230, 232, 233, 234, 235, 239, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 245 schedule 28314 (start 28) gridRef17x802 := runRef17x802

theorem grid : Lift.gate 245 22 28 frame split 178169
    (Carrier.stop 245 schedule gridRef17x802) = true := by decide +kernel

theorem entered : Lift.Entry rule 178169 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-34,54,58⟩ 244 28 178169
    (Carrier.stop 245 schedule gridRef17x802) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 178169 ≤ 244 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 178169 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 183, 186, 188, 189, 192, 197, 198, 199, 200, 201, 204, 205, 206, 207, 209, 211, 212, 213, 219, 221, 223, 225, 226, 229, 230, 232, 233, 234, 235, 239, 240]

theorem transferred : RawEntry witness split 178169 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 178169 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 178169 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=178169) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (178169+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=178169) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 244 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 178169 frame ∧
      Highway (fun i => orbit v (178169+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=244) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x802
