import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x301 186 0xc00000100200300400500000100000000100000100200300400500000100000100200000000000000000000000000000000100200000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 2012
#last_grid gridRef13x301 runRef13x301

namespace Ref13x301
def rule := Lift.literal 185 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 150, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 165, 167, 173, 175, 176, 178, 184]
def split : Second.Split 11 := ⟨6,4,10,2,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xc00000100200300400500000100000000100000100200300400500000100000100200000000000000000000000000000000100200000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 150, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 165, 167, 173, 175, 176, 178, 184]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=185) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 150, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 165, 167, 173, 175, 176, 178, 184]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 2012 (start 11) gridRef13x301 := runRef13x301

theorem grid : Lift.gate 186 24 11 frame split 23350
    (Carrier.stop 186 schedule gridRef13x301) = true := by decide +kernel

theorem entered : Lift.Entry rule 23350 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-17,30,31⟩ 185 11 23350
    (Carrier.stop 186 schedule gridRef13x301) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23350 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23350 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 184 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 150, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 165, 167, 173, 175, 176, 178, 184]

theorem transferred : RawEntry witness split 23350 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23350 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23350 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=23350) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23350+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=23350) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23350 frame ∧
      Highway (fun i => orbit v (23350+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x301
