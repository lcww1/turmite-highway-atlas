import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x448 181 0x1000000000100000100200000000100000000100000000000100200000100200300000100000100000100000000100200000100200300400500000100200000000000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 3656
#last_grid gridRef17x448 runRef17x448

namespace Ref17x448
def rule := Lift.literal 180 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 162, 165, 166, 167, 169, 170, 172, 173, 176, 178, 179]
def split : Second.Split 15 := ⟨10,13,15,2,0,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0x1000000000100000100200000000100000000100000000000100200000100200300000100000100000100000000100200000100200300400500000100200000000000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 181 schedule :=
  Lift.checked (k:=180) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 162, 165, 166, 167, 169, 170, 172, 173, 176, 178, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=180) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 162, 165, 166, 167, 169, 170, 172, 173, 176, 178, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 181 schedule 3656 (start 23) gridRef17x448 := runRef17x448

theorem grid : Lift.gate 181 18 23 frame split 35717
    (Carrier.stop 181 schedule gridRef17x448) = true := by decide +kernel

theorem entered : Lift.Entry rule 35717 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-12,31,27⟩ 180 23 35717
    (Carrier.stop 181 schedule gridRef17x448) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35717 ≤ 180 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35717 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 162, 165, 166, 167, 169, 170, 172, 173, 176, 178, 179]

theorem transferred : RawEntry witness split 35717 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35717 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35717 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=35717) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35717+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=35717) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 180 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35717 frame ∧
      Highway (fun i => orbit v (35717+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=180) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x448
