import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x269 182 0xc00000000100000100200000100000000000100200300000000100200000000000100200300400000100200000000000100000000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 7974
#last_grid gridRef13x269 runRef13x269

namespace Ref13x269
def rule := Lift.literal 181 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 148, 150, 151, 152, 155, 160, 161, 162, 165, 166, 170, 171, 172, 174, 177, 179, 180]
def split : Second.Split 11 := ⟨6,7,6,2,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00000000100000100200000100000000000100200300000000100200000000000100200300400000100200000000000100000000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 148, 150, 151, 152, 155, 160, 161, 162, 165, 166, 170, 171, 172, 174, 177, 179, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=181) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 148, 150, 151, 152, 155, 160, 161, 162, 165, 166, 170, 171, 172, 174, 177, 179, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 7974 (start 20) gridRef13x269 := runRef13x269

theorem grid : Lift.gate 182 13 20 frame split 51237
    (Carrier.stop 182 schedule gridRef13x269) = true := by decide +kernel

theorem entered : Lift.Entry rule 51237 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-19,39,32⟩ 181 20 51237
    (Carrier.stop 182 schedule gridRef13x269) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51237 ≤ 181 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51237 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 148, 150, 151, 152, 155, 160, 161, 162, 165, 166, 170, 171, 172, 174, 177, 179, 180]

theorem transferred : RawEntry witness split 51237 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51237 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51237 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=51237) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51237+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=51237) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 181 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51237 frame ∧
      Highway (fun i => orbit v (51237+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=181) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x269
