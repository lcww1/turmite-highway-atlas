import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x450 205 0x1000000000000100000100000100000100000100200300000000000100200300000000000000100000000000100200000000000000000100200300000000100200300000000000100200000000100000000000000100000100000000100000100000000000100200300400500000100200300400000000000100000000000100000100000000000000000100200300000100000000000100000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 14 "" 16384 4851
#last_grid gridRef17x450 runRef17x450

namespace Ref17x450
def rule := Lift.literal 204 [15, 32, 49, 66, 83, 101, 102, 103, 105, 106, 107, 109, 113, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 132, 138, 139, 140, 142, 144, 145, 147, 149, 150, 151, 152, 154, 155, 158, 159, 160, 164, 165, 169, 170, 171, 172, 173, 176, 177, 178, 180, 181, 182, 183, 187, 188, 189, 193, 195, 197, 199, 201, 202, 203]
def split : Second.Split 15 := ⟨2,0,2,10,13,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,21),.west⟩
def schedule := 0x1000000000000100000100000100000100000100200300000000000100200300000000000000100000000000100200000000000000000100200300000000100200300000000000100200000000100000000000000100000100000000100000100000000000100200300400500000100200300400000000000100000000000100000100000000000000000100200300000100000000000100000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 205 schedule :=
  Lift.checked (k:=204) (rs:=[15, 32, 49, 66, 83, 101, 102, 103, 105, 106, 107, 109, 113, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 132, 138, 139, 140, 142, 144, 145, 147, 149, 150, 151, 152, 154, 155, 158, 159, 160, 164, 165, 169, 170, 171, 172, 173, 176, 177, 178, 180, 181, 182, 183, 187, 188, 189, 193, 195, 197, 199, 201, 202, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=204) (rs:=[15, 32, 49, 66, 83, 101, 102, 103, 105, 106, 107, 109, 113, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 132, 138, 139, 140, 142, 144, 145, 147, 149, 150, 151, 152, 154, 155, 158, 159, 160, 164, 165, 169, 170, 171, 172, 173, 176, 177, 178, 180, 181, 182, 183, 187, 188, 189, 193, 195, 197, 199, 201, 202, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 205 schedule 4851 (start 14) gridRef17x450 := runRef17x450

theorem grid : Lift.gate 205 15 14 frame split 46238
    (Carrier.stop 205 schedule gridRef17x450) = true := by decide +kernel

theorem entered : Lift.Entry rule 46238 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-14,28,39⟩ 204 14 46238
    (Carrier.stop 205 schedule gridRef17x450) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46238 ≤ 204 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46238 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [15, 32, 49, 66, 83, 101, 102, 103, 105, 106, 107, 109, 113, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 132, 138, 139, 140, 142, 144, 145, 147, 149, 150, 151, 152, 154, 155, 158, 159, 160, 164, 165, 169, 170, 171, 172, 173, 176, 177, 178, 180, 181, 182, 183, 187, 188, 189, 193, 195, 197, 199, 201, 202, 203]

theorem transferred : RawEntry witness split 46238 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46238 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46238 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=46238) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46238+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=46238) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 204 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46238 frame ∧
      Highway (fun i => orbit v (46238+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=204) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x450
