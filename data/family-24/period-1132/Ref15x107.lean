import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x107 202 0xe00f01001100000100200000100000000000000000000100000000100000100200000000100200300000100200300400500600700000100200300400000000000000100000000000000100200000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 9967
#last_grid gridRef15x107 runRef15x107

namespace Ref15x107
def rule := Lift.literal 201 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 159, 160, 161, 166, 174, 178, 179, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 197]
def split : Second.Split 13 := ⟨10,4,4,0,7,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f01001100000100200000100000000000000000000100000000100000100200000000100200300000100200300400500600700000100200300400000000000000100000000000000100200000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 159, 160, 161, 166, 174, 178, 179, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=201) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 159, 160, 161, 166, 174, 178, 179, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 9967 (start 16) gridRef15x107 := runRef15x107

theorem grid : Lift.gate 202 13 16 frame split 74387
    (Carrier.stop 202 schedule gridRef15x107) = true := by decide +kernel

theorem entered : Lift.Entry rule 74387 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-18,40,43⟩ 201 16 74387
    (Carrier.stop 202 schedule gridRef15x107) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74387 ≤ 201 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74387 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 197 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 159, 160, 161, 166, 174, 178, 179, 182, 184, 185, 187, 188, 189, 190, 191, 192, 194, 197]

theorem transferred : RawEntry witness split 74387 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74387 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74387 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74387) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74387+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74387) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 201 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74387 frame ∧
      Highway (fun i => orbit v (74387+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=201) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x107
