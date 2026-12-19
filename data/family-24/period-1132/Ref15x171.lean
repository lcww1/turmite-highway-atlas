import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x171 213 0xe00f01001101201301401501600000000000000000100000000100000100000000000100000100200300000100000100000000000100200000100200000100200000100000000000100200000000100000100000100200000100200000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 7547
#last_grid gridRef15x171 runRef15x171

namespace Ref15x171
def rule := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 165, 166, 167, 169, 172, 175, 178, 179, 180, 182, 184, 188, 190, 191, 192, 194, 196, 197, 199, 200, 201, 202, 203]
def split : Second.Split 13 := ⟨1,0,3,9,11,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f01001101201301401501600000000000000000100000000100000100000000000100000100200300000100000100000000000100200000100200000100200000100000000000100200000000100000100000100200000100200000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 165, 166, 167, 169, 172, 175, 178, 179, 180, 182, 184, 188, 190, 191, 192, 194, 196, 197, 199, 200, 201, 202, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 165, 166, 167, 169, 172, 175, 178, 179, 180, 182, 184, 188, 190, 191, 192, 194, 196, 197, 199, 200, 201, 202, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 7547 (start 20) gridRef15x171 := runRef15x171

theorem grid : Lift.gate 213 13 20 frame split 56159
    (Carrier.stop 213 schedule gridRef15x171) = true := by decide +kernel

theorem entered : Lift.Entry rule 56159 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-14,33,37⟩ 212 20 56159
    (Carrier.stop 213 schedule gridRef15x171) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56159 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56159 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 165, 166, 167, 169, 172, 175, 178, 179, 180, 182, 184, 188, 190, 191, 192, 194, 196, 197, 199, 200, 201, 202, 203]

theorem transferred : RawEntry witness split 56159 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56159 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56159 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=56159) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56159+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=56159) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56159 frame ∧
      Highway (fun i => orbit v (56159+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x171
