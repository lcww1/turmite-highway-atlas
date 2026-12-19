import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x317 228 0x1001101200000000100200000100200000000100000000100200000000100000000100000000000000100000000000100200300400000100200000000100000100200000100000000000000100200000100000100200000100000000000100000100200000100000000100000000000000100200300400500000100000000000000100200000000000100000100000100200000000100200000000100000000000100000100000100000000000000000100000000000100000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 28 "" 16384 18544
#last_grid gridRef17x317 runRef17x317

namespace Ref17x317
def rule := Lift.literal 227 [15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 183, 186, 188, 189, 192, 197, 198, 199, 201, 202, 203, 204, 206, 207, 209, 210, 213, 214, 216, 217, 220, 223, 224]
def split : Second.Split 15 := ⟨11,8,2,1,5,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-24),.south⟩
def schedule := 0x1001101200000000100200000100200000000100000000100200000000100000000100000000000000100000000000100200300400000100200000000100000100200000100000000000000100200000100000100200000100000000000100000100200000100000000100000000000000100200300400500000100000000000000100200000000000100000100000100200000000100200000000100000000000100000100000100000000000000000100000000000100000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 183, 186, 188, 189, 192, 197, 198, 199, 201, 202, 203, 204, 206, 207, 209, 210, 213, 214, 216, 217, 220, 223, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=227) (rs:=[15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 183, 186, 188, 189, 192, 197, 198, 199, 201, 202, 203, 204, 206, 207, 209, 210, 213, 214, 216, 217, 220, 223, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 18544 (start 28) gridRef17x317 := runRef17x317

theorem grid : Lift.gate 228 18 28 frame split 128737
    (Carrier.stop 228 schedule gridRef17x317) = true := by decide +kernel

theorem entered : Lift.Entry rule 128737 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-30,49,50⟩ 227 28 128737
    (Carrier.stop 228 schedule gridRef17x317) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 128737 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 128737 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 183, 186, 188, 189, 192, 197, 198, 199, 201, 202, 203, 204, 206, 207, 209, 210, 213, 214, 216, 217, 220, 223, 224]

theorem transferred : RawEntry witness split 128737 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 128737 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 128737 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=128737) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (128737+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=128737) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 128737 frame ∧
      Highway (fun i => orbit v (128737+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x317
