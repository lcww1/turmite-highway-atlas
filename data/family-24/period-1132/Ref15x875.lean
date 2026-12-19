import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x875 192 0xe00f01001100000100200000000100200300400000000000000000000000100000000100200000000000100000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 5831
#last_grid gridRef15x875 runRef15x875

namespace Ref15x875
def rule := Lift.literal 191 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 164, 165, 166, 169, 170, 172, 173, 174, 175, 176, 177, 178, 183, 184, 187]
def split : Second.Split 13 := ⟨5,2,7,5,9,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f01001100000100200000000100200300400000000000000000000000100000000100200000000000100000100200300000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 164, 165, 166, 169, 170, 172, 173, 174, 175, 176, 177, 178, 183, 184, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=191) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 164, 165, 166, 169, 170, 172, 173, 174, 175, 176, 177, 178, 183, 184, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 5831 (start 21) gridRef15x875 := runRef15x875

theorem grid : Lift.gate 192 13 21 frame split 46619
    (Carrier.stop 192 schedule gridRef15x875) = true := by decide +kernel

theorem entered : Lift.Entry rule 46619 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-14,34,33⟩ 191 21 46619
    (Carrier.stop 192 schedule gridRef15x875) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46619 ≤ 191 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46619 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 162, 164, 165, 166, 169, 170, 172, 173, 174, 175, 176, 177, 178, 183, 184, 187]

theorem transferred : RawEntry witness split 46619 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46619 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46619 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46619) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46619+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46619) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 191 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46619 frame ∧
      Highway (fun i => orbit v (46619+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=191) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x875
