import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x678 184 0xe00f00000100000100000100200300400000000100200300400000100000000100000000000100200300000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 5023
#last_grid gridRef15x678 runRef15x678

namespace Ref15x678
def rule := Lift.literal 183 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 159, 160, 161, 163, 164, 166, 171, 172, 177, 179, 181]
def split : Second.Split 13 := ⟨4,0,6,6,11,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00f00000100000100000100200300400000000100200300400000100000000100000000000100200300000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 159, 160, 161, 163, 164, 166, 171, 172, 177, 179, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=183) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 159, 160, 161, 163, 164, 166, 171, 172, 177, 179, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 5023 (start 23) gridRef15x678 := runRef15x678

theorem grid : Lift.gate 184 13 23 frame split 44735
    (Carrier.stop 184 schedule gridRef15x678) = true := by decide +kernel

theorem entered : Lift.Entry rule 44735 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-14,36,36⟩ 183 23 44735
    (Carrier.stop 184 schedule gridRef15x678) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44735 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44735 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 159, 160, 161, 163, 164, 166, 171, 172, 177, 179, 181]

theorem transferred : RawEntry witness split 44735 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44735 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44735 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44735) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44735+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44735) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44735 frame ∧
      Highway (fun i => orbit v (44735+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x678
