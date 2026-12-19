import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x192 217 0x1001101200000100200000000100000000000100000000000100000000000100200000000100000000000100000100200300400500600000100000100200300400500600700800900a00b00000100000100200300000000000100000100000100000000100200000100200300400500000100200000000000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 31 "" 16384 8642
#last_grid gridRef17x192 runRef17x192

namespace Ref17x192
def rule := Lift.literal 216 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 159, 160, 164, 166, 178, 180, 187, 189, 190, 191, 193, 194, 197, 198, 199, 201, 202, 203, 205, 206, 207, 209, 210, 213]
def split : Second.Split 15 := ⟨12,1,15,0,12,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-8),.south⟩
def schedule := 0x1001101200000100200000000100000000000100000000000100000000000100200000000100000000000100000100200300400500600000100000100200300400500600700800900a00b00000100000100200300000000000100000100000100000000100200000100200300400500000100200000000000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 159, 160, 164, 166, 178, 180, 187, 189, 190, 191, 193, 194, 197, 198, 199, 201, 202, 203, 205, 206, 207, 209, 210, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=216) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 159, 160, 164, 166, 178, 180, 187, 189, 190, 191, 193, 194, 197, 198, 199, 201, 202, 203, 205, 206, 207, 209, 210, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 8642 (start 31) gridRef17x192 := runRef17x192

theorem grid : Lift.gate 217 20 31 frame split 75881
    (Carrier.stop 217 schedule gridRef17x192) = true := by decide +kernel

theorem entered : Lift.Entry rule 75881 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-16,42,40⟩ 216 31 75881
    (Carrier.stop 217 schedule gridRef17x192) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75881 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75881 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 159, 160, 164, 166, 178, 180, 187, 189, 190, 191, 193, 194, 197, 198, 199, 201, 202, 203, 205, 206, 207, 209, 210, 213]

theorem transferred : RawEntry witness split 75881 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75881 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75881 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=75881) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75881+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=75881) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75881 frame ∧
      Highway (fun i => orbit v (75881+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x192
