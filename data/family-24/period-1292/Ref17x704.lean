import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x704 181 0x1000000000000000000000000000000000100000000000100000000000100200300000000100000000000100200000000000000000000100000000000100000100000100200000100000100200300400000100000000000000000100200300000000100200300400500000000100200300000100000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 5280
#last_grid gridRef17x704 runRef17x704

namespace Ref17x704
def rule := Lift.literal 180 [15, 32, 49, 66, 83, 100, 102, 103, 105, 109, 110, 116, 117, 121, 122, 123, 124, 125, 127, 132, 134, 137, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 153, 154, 155, 157, 158, 162, 163, 164, 166, 167, 168, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179]
def split : Second.Split 15 := ⟨3,2,0,9,11,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(27,1),.east⟩
def schedule := 0x1000000000000000000000000000000000100000000000100000000000100200300000000100000000000100200000000000000000000100000000000100000100000100200000100000100200300400000100000000000000000100200300000000100200300400500000000100200300000100000000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[15, 32, 49, 66, 83, 100, 102, 103, 105, 109, 110, 116, 117, 121, 122, 123, 124, 125, 127, 132, 134, 137, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 153, 154, 155, 157, 158, 162, 163, 164, 166, 167, 168, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=180) (rs:=[15, 32, 49, 66, 83, 100, 102, 103, 105, 109, 110, 116, 117, 121, 122, 123, 124, 125, 127, 132, 134, 137, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 153, 154, 155, 157, 158, 162, 163, 164, 166, 167, 168, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 5280 (start 23) gridRef17x704 := runRef17x704

theorem grid : Lift.gate 181 32 23 frame split 69250
    (Carrier.stop 181 schedule gridRef17x704) = true := by decide +kernel

theorem entered : Lift.Entry rule 69250 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-19,48,36⟩ 180 23 69250
    (Carrier.stop 181 schedule gridRef17x704) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69250 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69250 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [15, 32, 49, 66, 83, 100, 102, 103, 105, 109, 110, 116, 117, 121, 122, 123, 124, 125, 127, 132, 134, 137, 139, 141, 142, 143, 145, 146, 147, 148, 149, 150, 153, 154, 155, 157, 158, 162, 163, 164, 166, 167, 168, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179]

theorem transferred : RawEntry witness split 69250 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69250 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69250 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=69250) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69250+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=69250) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69250 frame ∧
      Highway (fun i => orbit v (69250+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x704
