import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1089 228 0x1001101201301400000000100000100000100000000100000000100000000000100000100000000100200000000100000000100200000100000100000000100000100200300400500000100200300000000000000100000000100000000100200300400000000000000000000100200000000000000000100200300000000100200300400500000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 28 "" 16384 7466
#last_grid gridRef17x1089 runRef17x1089

namespace Ref17x1089
def rule := Lift.literal 227 [15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 185, 187, 188, 190, 192, 195, 196, 198, 199, 202, 203, 205, 207, 208, 209, 211, 212, 214, 215, 217, 219, 221, 222]
def split : Second.Split 15 := ⟨8,1,14,4,12,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-18),.south⟩
def schedule := 0x1001101201301400000000100000100000100000000100000000100000000000100000100000000100200000000100000000100200000100000100000000100000100200300400500000100200300000000000000100000000100000000100200300400000000000000000000100200000000000000000100200300000000100200300400500000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 185, 187, 188, 190, 192, 195, 196, 198, 199, 202, 203, 205, 207, 208, 209, 211, 212, 214, 215, 217, 219, 221, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=227) (rs:=[15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 185, 187, 188, 190, 192, 195, 196, 198, 199, 202, 203, 205, 207, 208, 209, 211, 212, 214, 215, 217, 219, 221, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 7466 (start 28) gridRef17x1089 := runRef17x1089

theorem grid : Lift.gate 228 13 28 frame split 75845
    (Carrier.stop 228 schedule gridRef17x1089) = true := by decide +kernel

theorem entered : Lift.Entry rule 75845 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-19,42,40⟩ 227 28 75845
    (Carrier.stop 228 schedule gridRef17x1089) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 75845 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 75845 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 185, 187, 188, 190, 192, 195, 196, 198, 199, 202, 203, 205, 207, 208, 209, 211, 212, 214, 215, 217, 219, 221, 222]

theorem transferred : RawEntry witness split 75845 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 75845 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 75845 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=75845) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (75845+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=75845) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 75845 frame ∧
      Highway (fun i => orbit v (75845+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1089
