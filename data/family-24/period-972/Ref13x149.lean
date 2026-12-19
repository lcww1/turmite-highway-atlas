import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x149 197 0xc00000100200000100200000000100200300400500600000100200000000000000100200300000000000000100200000000000100000100200000000100000100200300000000100200300000100000000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 7502
#last_grid gridRef13x149 runRef13x149

namespace Ref13x149
def rule := Lift.literal 196 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 144, 146, 150, 151, 155, 157, 158, 161, 163, 164, 165, 168, 169, 170, 171, 175, 176, 177, 178, 181, 188, 189, 192, 195]
def split : Second.Split 11 := ⟨7,7,6,1,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00000100200000100200000000100200300400500600000100200000000000000100200300000000000000100200000000000100000100200000000100000100200300000000100200300000100000000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 144, 146, 150, 151, 155, 157, 158, 161, 163, 164, 165, 168, 169, 170, 171, 175, 176, 177, 178, 181, 188, 189, 192, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=196) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 144, 146, 150, 151, 155, 157, 158, 161, 163, 164, 165, 168, 169, 170, 171, 175, 176, 177, 178, 181, 188, 189, 192, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 7502 (start 15) gridRef13x149 := runRef13x149

theorem grid : Lift.gate 197 14 15 frame split 50089
    (Carrier.stop 197 schedule gridRef13x149) = true := by decide +kernel

theorem entered : Lift.Entry rule 50089 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-20,36,36⟩ 196 15 50089
    (Carrier.stop 197 schedule gridRef13x149) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 50089 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 50089 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 144, 146, 150, 151, 155, 157, 158, 161, 163, 164, 165, 168, 169, 170, 171, 175, 176, 177, 178, 181, 188, 189, 192, 195]

theorem transferred : RawEntry witness split 50089 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 50089 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 50089 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=50089) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (50089+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=50089) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 50089 frame ∧
      Highway (fun i => orbit v (50089+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x149
