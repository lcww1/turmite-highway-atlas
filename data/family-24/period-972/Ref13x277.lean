import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x277 176 0xc00d00e00f01000000000100200000000100000000100000100200000000000000000000000000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 2056
#last_grid gridRef13x277 runRef13x277

namespace Ref13x277
def rule := Lift.literal 175 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 150, 151, 152, 153, 154, 155, 156, 157, 160, 162, 163, 165, 166, 169, 170]
def split : Second.Split 11 := ⟨6,6,10,2,3,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xc00d00e00f01000000000100200000000100000000100000100200000000000000000000000000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 176 schedule :=
  Lift.checked (k:=175) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 150, 151, 152, 153, 154, 155, 156, 157, 160, 162, 163, 165, 166, 169, 170]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=175) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 150, 151, 152, 153, 154, 155, 156, 157, 160, 162, 163, 165, 166, 169, 170]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 176 schedule 2056 (start 12) gridRef13x277 := runRef13x277

theorem grid : Lift.gate 176 24 12 frame split 24426
    (Carrier.stop 176 schedule gridRef13x277) = true := by decide +kernel

theorem entered : Lift.Entry rule 24426 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-17,31,30⟩ 175 12 24426
    (Carrier.stop 176 schedule gridRef13x277) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24426 ≤ 175 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24426 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 170 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 150, 151, 152, 153, 154, 155, 156, 157, 160, 162, 163, 165, 166, 169, 170]

theorem transferred : RawEntry witness split 24426 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24426 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24426 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=24426) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24426+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=24426) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 175 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24426 frame ∧
      Highway (fun i => orbit v (24426+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=175) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x277
