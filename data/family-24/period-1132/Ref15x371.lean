import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x371 187 0xe00f01001101200000000100000000100000100000100200300000000100000100000100000100000000000000000100000000000000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 5484
#last_grid gridRef15x371 runRef15x371

namespace Ref15x371
def rule := Lift.literal 186 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 152, 153, 154, 156, 157, 158, 159, 160, 162, 164, 166, 168, 169, 173, 175, 177, 178, 180, 181]
def split : Second.Split 13 := ⟨8,9,6,2,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00f01001101200000000100000000100000100000100200300000000100000100000100000100000000000000000100000000000000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 187 schedule :=
  Lift.checked (k:=186) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 152, 153, 154, 156, 157, 158, 159, 160, 162, 164, 166, 168, 169, 173, 175, 177, 178, 180, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=186) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 152, 153, 154, 156, 157, 158, 159, 160, 162, 164, 166, 168, 169, 173, 175, 177, 178, 180, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 187 schedule 5484 (start 20) gridRef15x371 := runRef15x371

theorem grid : Lift.gate 187 13 20 frame split 42665
    (Carrier.stop 187 schedule gridRef15x371) = true := by decide +kernel

theorem entered : Lift.Entry rule 42665 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-13,33,31⟩ 186 20 42665
    (Carrier.stop 187 schedule gridRef15x371) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42665 ≤ 186 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42665 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 152, 153, 154, 156, 157, 158, 159, 160, 162, 164, 166, 168, 169, 173, 175, 177, 178, 180, 181]

theorem transferred : RawEntry witness split 42665 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42665 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42665 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=42665) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42665+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=42665) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 186 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42665 frame ∧
      Highway (fun i => orbit v (42665+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=186) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x371
