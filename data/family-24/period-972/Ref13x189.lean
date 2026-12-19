import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x189 182 0xc00000000100200300000000100200300000000100000000000100000000100000000100200000000100000000000000000100000000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000000000100200000000000000100000100200000100200300000000000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 18 "" 16384 4730
#last_grid gridRef13x189 runRef13x189

namespace Ref13x189
def rule := Lift.literal 181 [11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 145, 146, 147, 149, 150, 151, 152, 153, 155, 156, 159, 160, 162, 163, 165, 166, 167, 169, 170, 174, 175, 179, 180]
def split : Second.Split 11 := ⟨1,5,9,7,4,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-10),.south⟩
def schedule := 0xc00000000100200300000000100200300000000100000000000100000000100000000100200000000100000000000000000100000000000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000000000100200000000000000100000100200000100200300000000000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 182 schedule :=
  Lift.checked (k:=181) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 145, 146, 147, 149, 150, 151, 152, 153, 155, 156, 159, 160, 162, 163, 165, 166, 167, 169, 170, 174, 175, 179, 180]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=181) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 145, 146, 147, 149, 150, 151, 152, 153, 155, 156, 159, 160, 162, 163, 165, 166, 167, 169, 170, 174, 175, 179, 180]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 182 schedule 4730 (start 18) gridRef13x189 := runRef13x189

theorem grid : Lift.gate 182 18 18 frame split 38093
    (Carrier.stop 182 schedule gridRef13x189) = true := by decide +kernel

theorem entered : Lift.Entry rule 38093 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-16,31,32⟩ 181 18 38093
    (Carrier.stop 182 schedule gridRef13x189) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38093 ≤ 181 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38093 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 180 [11, 24, 37, 50, 63, 75, 76, 78, 81, 82, 83, 87, 90, 92, 93, 94, 95, 98, 99, 100, 101, 102, 104, 117, 130, 143, 145, 146, 147, 149, 150, 151, 152, 153, 155, 156, 159, 160, 162, 163, 165, 166, 167, 169, 170, 174, 175, 179, 180]

theorem transferred : RawEntry witness split 38093 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38093 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38093 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38093) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38093+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38093) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 181 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38093 frame ∧
      Highway (fun i => orbit v (38093+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=181) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x189
