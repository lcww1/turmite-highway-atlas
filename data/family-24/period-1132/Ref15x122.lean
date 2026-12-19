import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x122 183 0xe00000000100200300400000100200000100000000000100200300000100000000100000100000100200000100200000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 5356
#last_grid gridRef15x122 runRef15x122

namespace Ref15x122
def rule := Lift.literal 182 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 164, 168, 169, 170, 172, 175, 180, 181]
def split : Second.Split 13 := ⟨0,8,10,10,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00000000100200300400000100200000100000000000100200300000100000000100000100000100200000100200000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 164, 168, 169, 170, 172, 175, 180, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 164, 168, 169, 170, 172, 175, 180, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 5356 (start 19) gridRef15x122 := runRef15x122

theorem grid : Lift.gate 183 13 19 frame split 40945
    (Carrier.stop 183 schedule gridRef15x122) = true := by decide +kernel

theorem entered : Lift.Entry rule 40945 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-13,32,30⟩ 182 19 40945
    (Carrier.stop 183 schedule gridRef15x122) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40945 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40945 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 154, 157, 159, 161, 162, 164, 168, 169, 170, 172, 175, 180, 181]

theorem transferred : RawEntry witness split 40945 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40945 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40945 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=40945) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40945+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=40945) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40945 frame ∧
      Highway (fun i => orbit v (40945+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x122
