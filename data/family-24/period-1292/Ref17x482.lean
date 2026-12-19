import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x482 222 0x1001101200000100000100200000100200300000100000000100200000100200300400000000100000000000000000000000100000100200000000100000100000100200300400500000000000000000100200300000000100200300000000000100200000000100000000000000100000100000000100000100000000000100200300400500000100200300400000000000100000000000100000100000000000000000100200300000100000000000100000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 17 "" 16384 8041
#last_grid gridRef17x482 runRef17x482

namespace Ref17x482
def rule := Lift.literal 221 [15, 32, 49, 66, 83, 101, 102, 103, 105, 106, 107, 109, 113, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 132, 138, 139, 140, 142, 144, 145, 147, 149, 150, 151, 152, 154, 155, 158, 159, 160, 164, 165, 169, 170, 171, 172, 173, 179, 181, 183, 184, 187, 189, 190, 191, 192, 193, 194, 195, 197, 198, 203, 206, 207, 209, 213, 216, 218]
def split : Second.Split 15 := ⟨2,2,2,10,11,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,21),.west⟩
def schedule := 0x1001101200000100000100200000100200300000100000000100200000100200300400000000100000000000000000000000100000100200000000100000100000100200300400500000000000000000100200300000000100200300000000000100200000000100000000000000100000100000000100000100000000000100200300400500000100200300400000000000100000000000100000100000000000000000100200300000100000000000100000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[15, 32, 49, 66, 83, 101, 102, 103, 105, 106, 107, 109, 113, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 132, 138, 139, 140, 142, 144, 145, 147, 149, 150, 151, 152, 154, 155, 158, 159, 160, 164, 165, 169, 170, 171, 172, 173, 179, 181, 183, 184, 187, 189, 190, 191, 192, 193, 194, 195, 197, 198, 203, 206, 207, 209, 213, 216, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=221) (rs:=[15, 32, 49, 66, 83, 101, 102, 103, 105, 106, 107, 109, 113, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 132, 138, 139, 140, 142, 144, 145, 147, 149, 150, 151, 152, 154, 155, 158, 159, 160, 164, 165, 169, 170, 171, 172, 173, 179, 181, 183, 184, 187, 189, 190, 191, 192, 193, 194, 195, 197, 198, 203, 206, 207, 209, 213, 216, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 8041 (start 17) gridRef17x482 := runRef17x482

theorem grid : Lift.gate 222 15 17 frame split 64222
    (Carrier.stop 222 schedule gridRef17x482) = true := by decide +kernel

theorem entered : Lift.Entry rule 64222 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,30,44⟩ 221 17 64222
    (Carrier.stop 222 schedule gridRef17x482) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64222 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64222 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [15, 32, 49, 66, 83, 101, 102, 103, 105, 106, 107, 109, 113, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 132, 138, 139, 140, 142, 144, 145, 147, 149, 150, 151, 152, 154, 155, 158, 159, 160, 164, 165, 169, 170, 171, 172, 173, 179, 181, 183, 184, 187, 189, 190, 191, 192, 193, 194, 195, 197, 198, 203, 206, 207, 209, 213, 216, 218]

theorem transferred : RawEntry witness split 64222 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64222 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64222 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=64222) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64222+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=64222) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64222 frame ∧
      Highway (fun i => orbit v (64222+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x482
