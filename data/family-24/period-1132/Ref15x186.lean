import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x186 204 0xe00f00000000000000100200300400500000000100200300400000000000000000100000000100000100200300400000100000000100000000000000100000000100000000100200000100200000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 8842
#last_grid gridRef15x186 runRef15x186

namespace Ref15x186
def rule := Lift.literal 203 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 155, 158, 159, 161, 162, 164, 165, 166, 167, 169, 170, 172, 177, 179, 180, 182, 183, 184, 185, 186, 191, 192, 198, 199, 200, 201]
def split : Second.Split 13 := ⟨9,10,9,1,1,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-16),.south⟩
def schedule := 0xe00f00000000000000100200300400500000000100200300400000000000000000100000000100000100200300400000100000000100000000000000100000000100000000100200000100200000100000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 155, 158, 159, 161, 162, 164, 165, 166, 167, 169, 170, 172, 177, 179, 180, 182, 183, 184, 185, 186, 191, 192, 198, 199, 200, 201]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=203) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 155, 158, 159, 161, 162, 164, 165, 166, 167, 169, 170, 172, 177, 179, 180, 182, 183, 184, 185, 186, 191, 192, 198, 199, 200, 201]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 8842 (start 24) gridRef15x186 := runRef15x186

theorem grid : Lift.gate 204 13 24 frame split 66437
    (Carrier.stop 204 schedule gridRef15x186) = true := by decide +kernel

theorem entered : Lift.Entry rule 66437 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-17,43,36⟩ 203 24 66437
    (Carrier.stop 204 schedule gridRef15x186) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 66437 ≤ 203 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 66437 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 201 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 152, 155, 158, 159, 161, 162, 164, 165, 166, 167, 169, 170, 172, 177, 179, 180, 182, 183, 184, 185, 186, 191, 192, 198, 199, 200, 201]

theorem transferred : RawEntry witness split 66437 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 66437 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 66437 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=66437) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (66437+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=66437) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 203 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 66437 frame ∧
      Highway (fun i => orbit v (66437+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=203) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x186
