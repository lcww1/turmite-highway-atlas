import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x372 258 0x1000000100200000100200000000000100000100200300400500000000100200000000000100000000000100200300400500600700000000100200300400500000000000100200300400500600000000100000000100200300400000000000100200300000000100000100200000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 31 "" 16384 9564
#last_grid gridRef17x372 runRef17x372

namespace Ref17x372
def rule := Lift.literal 257 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 188, 190, 191, 195, 196, 197, 202, 203, 205, 206, 213, 214, 215, 221, 222, 230, 231, 232, 234, 235, 236, 239, 240, 246, 248, 249, 250, 253, 256]
def split : Second.Split 15 := ⟨11,4,11,1,9,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1000000100200000100200000000000100000100200300400500000000100200000000000100000000000100200300400500600700000000100200300400500000000000100200300400500600000000100000000100200300400000000000100200300000000100000100200000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 258 schedule :=
  Lift.checked (k:=257) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 188, 190, 191, 195, 196, 197, 202, 203, 205, 206, 213, 214, 215, 221, 222, 230, 231, 232, 234, 235, 236, 239, 240, 246, 248, 249, 250, 253, 256]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=257) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 188, 190, 191, 195, 196, 197, 202, 203, 205, 206, 213, 214, 215, 221, 222, 230, 231, 232, 234, 235, 236, 239, 240, 246, 248, 249, 250, 253, 256]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 258 schedule 9564 (start 31) gridRef17x372 := runRef17x372

theorem grid : Lift.gate 258 15 31 frame split 102874
    (Carrier.stop 258 schedule gridRef17x372) = true := by decide +kernel

theorem entered : Lift.Entry rule 102874 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-22,47,50⟩ 257 31 102874
    (Carrier.stop 258 schedule gridRef17x372) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 102874 ≤ 257 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 102874 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 256 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 188, 190, 191, 195, 196, 197, 202, 203, 205, 206, 213, 214, 215, 221, 222, 230, 231, 232, 234, 235, 236, 239, 240, 246, 248, 249, 250, 253, 256]

theorem transferred : RawEntry witness split 102874 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 102874 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 102874 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=102874) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (102874+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=102874) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 257 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 102874 frame ∧
      Highway (fun i => orbit v (102874+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=257) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x372
