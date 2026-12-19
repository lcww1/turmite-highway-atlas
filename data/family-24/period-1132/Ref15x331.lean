import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x331 213 0xe00f01001100000000000000000100000100200000100000000000000100200000000000000000000100000000000000000100200300400500000100200000100000100200000100000000100000000100000100000000000000100200000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 8055
#last_grid gridRef15x331 runRef15x331

namespace Ref15x331
def rule := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 160, 161, 163, 164, 166, 169, 171, 174, 180, 181, 182, 183, 184, 186, 187, 188, 189, 190, 191, 194, 195, 196, 197, 199, 202, 204, 205, 206, 207, 208]
def split : Second.Split 13 := ⟨9,0,4,1,11,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00f01001100000000000000000100000100200000100000000000000100200000000000000000000100000000000000000100200300400500000100200000100000100200000100000000100000000100000100000000000000100200000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 160, 161, 163, 164, 166, 169, 171, 174, 180, 181, 182, 183, 184, 186, 187, 188, 189, 190, 191, 194, 195, 196, 197, 199, 202, 204, 205, 206, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 160, 161, 163, 164, 166, 169, 171, 174, 180, 181, 182, 183, 184, 186, 187, 188, 189, 190, 191, 194, 195, 196, 197, 199, 202, 204, 205, 206, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 8055 (start 16) gridRef15x331 := runRef15x331

theorem grid : Lift.gate 213 17 16 frame split 63195
    (Carrier.stop 213 schedule gridRef15x331) = true := by decide +kernel

theorem entered : Lift.Entry rule 63195 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-22,42,40⟩ 212 16 63195
    (Carrier.stop 213 schedule gridRef15x331) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63195 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63195 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 153, 154, 155, 156, 158, 160, 161, 163, 164, 166, 169, 171, 174, 180, 181, 182, 183, 184, 186, 187, 188, 189, 190, 191, 194, 195, 196, 197, 199, 202, 204, 205, 206, 207, 208]

theorem transferred : RawEntry witness split 63195 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63195 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63195 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=63195) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63195+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=63195) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63195 frame ∧
      Highway (fun i => orbit v (63195+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x331
