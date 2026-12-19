import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x305 209 0xc00000100000100200300000100000100000000100000000100200000000100000000000100000000100000000100200300000100200000100200000000100200000100200300400500600700800900000100000000100000000100000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 18 "" 16384 11891
#last_grid gridRef13x305 runRef13x305

namespace Ref13x305
def rule := Lift.literal 208 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 149, 150, 152, 153, 155, 165, 168, 169, 172, 175, 179, 180, 182, 183, 185, 186, 187, 189, 190, 193, 194, 196, 197, 199, 201, 205, 207]
def split : Second.Split 11 := ⟨2,5,5,6,4,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00000100000100200300000100000100000000100000000100200000000100000000000100000000100000000100200300000100200000100200000000100200000100200300400500600700800900000100000000100000000100000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 209 schedule :=
  Lift.checked (k:=208) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 149, 150, 152, 153, 155, 165, 168, 169, 172, 175, 179, 180, 182, 183, 185, 186, 187, 189, 190, 193, 194, 196, 197, 199, 201, 205, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=208) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 149, 150, 152, 153, 155, 165, 168, 169, 172, 175, 179, 180, 182, 183, 185, 186, 187, 189, 190, 193, 194, 196, 197, 199, 201, 205, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 209 schedule 11891 (start 18) gridRef13x305 := runRef13x305

theorem grid : Lift.gate 209 13 18 frame split 65391
    (Carrier.stop 209 schedule gridRef13x305) = true := by decide +kernel

theorem entered : Lift.Entry rule 65391 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-20,40,38⟩ 208 18 65391
    (Carrier.stop 209 schedule gridRef13x305) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65391 ≤ 208 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65391 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 149, 150, 152, 153, 155, 165, 168, 169, 172, 175, 179, 180, 182, 183, 185, 186, 187, 189, 190, 193, 194, 196, 197, 199, 201, 205, 207]

theorem transferred : RawEntry witness split 65391 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65391 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65391 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=65391) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65391+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=65391) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 208 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65391 frame ∧
      Highway (fun i => orbit v (65391+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=208) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x305
