import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x465 200 0x1000000000000100000000000100200000100200000000000100000000100200300000000100200300400000100200300000000100000000100000000100200300000100000100000000100200000100200300400500000100200000000000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 5311
#last_grid gridRef17x465 runRef17x465

namespace Ref17x465
def rule := Lift.literal 199 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 160, 161, 163, 164, 166, 167, 171, 176, 177, 181, 182, 184, 185, 186, 189, 192, 193, 194, 196, 197, 198]
def split : Second.Split 15 := ⟨2,1,1,10,12,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-9),.south⟩
def schedule := 0x1000000000000100000000000100200000100200000000000100000000100200300000000100200300400000100200300000000100000000100000000100200300000100000100000000100200000100200300400500000100200000000000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 160, 161, 163, 164, 166, 167, 171, 176, 177, 181, 182, 184, 185, 186, 189, 192, 193, 194, 196, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=199) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 160, 161, 163, 164, 166, 167, 171, 176, 177, 181, 182, 184, 185, 186, 189, 192, 193, 194, 196, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 5311 (start 25) gridRef17x465 := runRef17x465

theorem grid : Lift.gate 200 17 25 frame split 48879
    (Carrier.stop 200 schedule gridRef17x465) = true := by decide +kernel

theorem entered : Lift.Entry rule 48879 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-14,36,34⟩ 199 25 48879
    (Carrier.stop 200 schedule gridRef17x465) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 48879 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 48879 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 160, 161, 163, 164, 166, 167, 171, 176, 177, 181, 182, 184, 185, 186, 189, 192, 193, 194, 196, 197, 198]

theorem transferred : RawEntry witness split 48879 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 48879 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 48879 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=48879) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (48879+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=48879) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 48879 frame ∧
      Highway (fun i => orbit v (48879+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x465
