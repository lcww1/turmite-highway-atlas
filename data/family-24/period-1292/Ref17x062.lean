import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x062 203 0x1000000000100000100200000000000000000000000100000100200300400000100000100000000100200000100000100000100200300000100000000100000000000000000000100200000000000000000100200300000000100200300400500000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 2378
#last_grid gridRef17x062 runRef17x062

namespace Ref17x062
def rule := Lift.literal 202 [15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 163, 164, 166, 170, 172, 174, 177, 178, 180, 182, 187, 189, 190, 191, 192, 193, 194, 195, 198, 200, 201]
def split : Second.Split 15 := ⟨0,3,14,12,10,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-16),.south⟩
def schedule := 0x1000000000100000100200000000000000000000000100000100200300400000100000100000000100200000100000100000100200300000100000000100000000000000000000100200000000000000000100200300000000100200300400500000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 163, 164, 166, 170, 172, 174, 177, 178, 180, 182, 187, 189, 190, 191, 192, 193, 194, 195, 198, 200, 201]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=202) (rs:=[15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 163, 164, 166, 170, 172, 174, 177, 178, 180, 182, 187, 189, 190, 191, 192, 193, 194, 195, 198, 200, 201]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 2378 (start 22) gridRef17x062 := runRef17x062

theorem grid : Lift.gate 203 13 22 frame split 31349
    (Carrier.stop 203 schedule gridRef17x062) = true := by decide +kernel

theorem entered : Lift.Entry rule 31349 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-17,25,33⟩ 202 22 31349
    (Carrier.stop 203 schedule gridRef17x062) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31349 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31349 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 201 [15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 163, 164, 166, 170, 172, 174, 177, 178, 180, 182, 187, 189, 190, 191, 192, 193, 194, 195, 198, 200, 201]

theorem transferred : RawEntry witness split 31349 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31349 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31349 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=31349) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31349+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=31349) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31349 frame ∧
      Highway (fun i => orbit v (31349+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x062
