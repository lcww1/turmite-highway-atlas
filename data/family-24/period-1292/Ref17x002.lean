import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x002 206 0x1001100000100000000000100000100200000000100200000000100200300000000000100200000100000000000100200000000000000000100200300000000100200300000000000100200000000100000000000000100000100000000100000100000000000100200300400500000100200300400000000000100000000000100000100000000000000000100200300000100000000000100000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 7399
#last_grid gridRef17x002 runRef17x002

namespace Ref17x002
def rule := Lift.literal 205 [15, 32, 49, 66, 83, 101, 102, 103, 105, 106, 107, 109, 113, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 132, 138, 139, 140, 142, 144, 145, 147, 149, 150, 151, 152, 154, 155, 158, 159, 160, 164, 165, 169, 170, 171, 172, 173, 176, 177, 178, 180, 183, 184, 185, 189, 190, 193, 194, 197, 199, 200, 201, 203]
def split : Second.Split 15 := ⟨0,0,2,12,13,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,21),.west⟩
def schedule := 0x1001100000100000000000100000100200000000100200000000100200300000000000100200000100000000000100200000000000000000100200300000000100200300000000000100200000000100000000000000100000100000000100000100000000000100200300400500000100200300400000000000100000000000100000100000000000000000100200300000100000000000100000000000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[15, 32, 49, 66, 83, 101, 102, 103, 105, 106, 107, 109, 113, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 132, 138, 139, 140, 142, 144, 145, 147, 149, 150, 151, 152, 154, 155, 158, 159, 160, 164, 165, 169, 170, 171, 172, 173, 176, 177, 178, 180, 183, 184, 185, 189, 190, 193, 194, 197, 199, 200, 201, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=205) (rs:=[15, 32, 49, 66, 83, 101, 102, 103, 105, 106, 107, 109, 113, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 132, 138, 139, 140, 142, 144, 145, 147, 149, 150, 151, 152, 154, 155, 158, 159, 160, 164, 165, 169, 170, 171, 172, 173, 176, 177, 178, 180, 183, 184, 185, 189, 190, 193, 194, 197, 199, 200, 201, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 7399 (start 19) gridRef17x002 := runRef17x002

theorem grid : Lift.gate 206 15 19 frame split 69958
    (Carrier.stop 206 schedule gridRef17x002) = true := by decide +kernel

theorem entered : Lift.Entry rule 69958 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-22,32,47⟩ 205 19 69958
    (Carrier.stop 206 schedule gridRef17x002) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69958 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69958 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [15, 32, 49, 66, 83, 101, 102, 103, 105, 106, 107, 109, 113, 114, 115, 116, 117, 119, 121, 122, 123, 125, 126, 127, 132, 138, 139, 140, 142, 144, 145, 147, 149, 150, 151, 152, 154, 155, 158, 159, 160, 164, 165, 169, 170, 171, 172, 173, 176, 177, 178, 180, 183, 184, 185, 189, 190, 193, 194, 197, 199, 200, 201, 203]

theorem transferred : RawEntry witness split 69958 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69958 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69958 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=69958) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69958+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=69958) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69958 frame ∧
      Highway (fun i => orbit v (69958+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x002
