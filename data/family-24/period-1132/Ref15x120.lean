import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x120 201 0xe00f00000100000100200000100200300000100000000100200000000100000100000100200300400500600700000100200300400500600700000000000100000000100000000100200000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 6863
#last_grid gridRef15x120 runRef15x120

namespace Ref15x120
def rule := Lift.literal 200 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 154, 155, 157, 158, 160, 161, 162, 170, 178, 180, 182, 183, 186, 187, 189, 193, 196, 198]
def split : Second.Split 13 := ⟨10,3,5,0,8,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00f00000100000100200000100200300000100000000100200000000100000100000100200300400500600700000100200300400500600700000000000100000000100000000100200000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 154, 155, 157, 158, 160, 161, 162, 170, 178, 180, 182, 183, 186, 187, 189, 193, 196, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=200) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 154, 155, 157, 158, 160, 161, 162, 170, 178, 180, 182, 183, 186, 187, 189, 193, 196, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 6863 (start 23) gridRef15x120 := runRef15x120

theorem grid : Lift.gate 201 13 23 frame split 52439
    (Carrier.stop 201 schedule gridRef15x120) = true := by decide +kernel

theorem entered : Lift.Entry rule 52439 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-12,36,34⟩ 200 23 52439
    (Carrier.stop 201 schedule gridRef15x120) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52439 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52439 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 154, 155, 157, 158, 160, 161, 162, 170, 178, 180, 182, 183, 186, 187, 189, 193, 196, 198]

theorem transferred : RawEntry witness split 52439 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52439 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52439 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52439) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52439+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52439) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52439 frame ∧
      Highway (fun i => orbit v (52439+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x120
