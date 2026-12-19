import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x874 186 0xe00f00000100200000000000000000100000100200000000000000000000100200000000000100000100000100200300400500000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 5334
#last_grid gridRef15x874 runRef15x874

namespace Ref15x874
def rule := Lift.literal 185 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 157, 159, 161, 162, 163, 166, 167, 168, 169, 170, 171, 174, 176, 177, 178, 179, 180, 183]
def split : Second.Split 13 := ⟨5,9,7,5,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00f00000100200000000000000000100000100200000000000000000000100200000000000100000100000100200300400500000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 157, 159, 161, 162, 163, 166, 167, 168, 169, 170, 171, 174, 176, 177, 178, 179, 180, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=185) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 157, 159, 161, 162, 163, 166, 167, 168, 169, 170, 171, 174, 176, 177, 178, 179, 180, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 5334 (start 20) gridRef15x874 := runRef15x874

theorem grid : Lift.gate 186 13 20 frame split 44985
    (Carrier.stop 186 schedule gridRef15x874) = true := by decide +kernel

theorem entered : Lift.Entry rule 44985 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-13,33,36⟩ 185 20 44985
    (Carrier.stop 186 schedule gridRef15x874) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44985 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44985 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 183 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 157, 159, 161, 162, 163, 166, 167, 168, 169, 170, 171, 174, 176, 177, 178, 179, 180, 183]

theorem transferred : RawEntry witness split 44985 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44985 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44985 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44985) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44985+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44985) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44985 frame ∧
      Highway (fun i => orbit v (44985+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x874
