import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x366 230 0x1000000100000000100200000000100000000100200300400000000100200300000100000000000000000000100200300400000100000000100000100200000000100000100000000000000100200000100200000000000000100200000100000100200000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 13444
#last_grid gridRef17x366 runRef17x366

namespace Ref17x366
def rule := Lift.literal 229 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 193, 194, 196, 201, 202, 203, 204, 205, 206, 208, 212, 213, 218, 219, 221, 222, 225, 226, 228]
def split : Second.Split 15 := ⟨1,8,14,11,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-9),.east⟩
def schedule := 0x1000000100000000100200000000100000000100200300400000000100200300000100000000000000000000100200300400000100000000100000100200000000100000100000000000000100200000100200000000000000100200000100000100200000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 193, 194, 196, 201, 202, 203, 204, 205, 206, 208, 212, 213, 218, 219, 221, 222, 225, 226, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=229) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 193, 194, 196, 201, 202, 203, 204, 205, 206, 208, 212, 213, 218, 219, 221, 222, 225, 226, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 13444 (start 23) gridRef17x366 := runRef17x366

theorem grid : Lift.gate 230 18 23 frame split 88830
    (Carrier.stop 230 schedule gridRef17x366) = true := by decide +kernel

theorem entered : Lift.Entry rule 88830 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-15,42,36⟩ 229 23 88830
    (Carrier.stop 230 schedule gridRef17x366) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 88830 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 88830 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 193, 194, 196, 201, 202, 203, 204, 205, 206, 208, 212, 213, 218, 219, 221, 222, 225, 226, 228]

theorem transferred : RawEntry witness split 88830 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 88830 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 88830 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=88830) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (88830+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=88830) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 88830 frame ∧
      Highway (fun i => orbit v (88830+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x366
