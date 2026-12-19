import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x648 218 0xe00000100200000000000000000100200300400500000100000000000000000100000100200300000000100000100000000000000000000000100000100200300400500000100000000100200000100000100200300000100200300400000000100200300000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 11129
#last_grid gridRef15x648 runRef15x648

namespace Ref15x648
def rule := Lift.literal 217 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 160, 164, 166, 169, 170, 172, 178, 180, 181, 182, 183, 184, 185, 186, 188, 190, 191, 195, 197, 198, 199, 200, 201, 203, 209, 210, 211, 212, 213, 216]
def split : Second.Split 13 := ⟨3,10,4,7,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-17),.south⟩
def schedule := 0xe00000100200000000000000000100200300400500000100000000000000000100000100200300000000100000100000000000000000000000100000100200300400500000100000000100200000100000100200300000100200300400000000100200300000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 160, 164, 166, 169, 170, 172, 178, 180, 181, 182, 183, 184, 185, 186, 188, 190, 191, 195, 197, 198, 199, 200, 201, 203, 209, 210, 211, 212, 213, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=217) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 160, 164, 166, 169, 170, 172, 178, 180, 181, 182, 183, 184, 185, 186, 188, 190, 191, 195, 197, 198, 199, 200, 201, 203, 209, 210, 211, 212, 213, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 11129 (start 18) gridRef15x648 := runRef15x648

theorem grid : Lift.gate 218 19 18 frame split 83903
    (Carrier.stop 218 schedule gridRef15x648) = true := by decide +kernel

theorem entered : Lift.Entry rule 83903 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-24,43,45⟩ 217 18 83903
    (Carrier.stop 218 schedule gridRef15x648) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83903 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83903 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 154, 155, 160, 164, 166, 169, 170, 172, 178, 180, 181, 182, 183, 184, 185, 186, 188, 190, 191, 195, 197, 198, 199, 200, 201, 203, 209, 210, 211, 212, 213, 216]

theorem transferred : RawEntry witness split 83903 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83903 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83903 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=83903) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83903+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=83903) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83903 frame ∧
      Highway (fun i => orbit v (83903+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x648
