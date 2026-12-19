import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x145 186 0xc00d00e00000000000000000000100000000100000100000000000000100200300400000100000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1918
#last_grid gridRef13x145 runRef13x145

namespace Ref13x145
def rule := Lift.literal 185 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 155, 156, 157, 158, 160, 162, 167, 168, 169, 170, 172, 174, 175, 177, 178, 179, 180, 181, 182]
def split : Second.Split 11 := ⟨7,7,10,1,2,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xc00d00e00000000000000000000100000000100000100000000000000100200300400000100000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 186 schedule :=
  Lift.checked (k:=185) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 155, 156, 157, 158, 160, 162, 167, 168, 169, 170, 172, 174, 175, 177, 178, 179, 180, 181, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=185) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 155, 156, 157, 158, 160, 162, 167, 168, 169, 170, 172, 174, 175, 177, 178, 179, 180, 181, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 186 schedule 1918 (start 11) gridRef13x145 := runRef13x145

theorem grid : Lift.gate 186 20 11 frame split 21086
    (Carrier.stop 186 schedule gridRef13x145) = true := by decide +kernel

theorem entered : Lift.Entry rule 21086 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,30,26⟩ 185 11 21086
    (Carrier.stop 186 schedule gridRef13x145) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21086 ≤ 185 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21086 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 155, 156, 157, 158, 160, 162, 167, 168, 169, 170, 172, 174, 175, 177, 178, 179, 180, 181, 182]

theorem transferred : RawEntry witness split 21086 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21086 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21086 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21086) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21086+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21086) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 185 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21086 frame ∧
      Highway (fun i => orbit v (21086+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=185) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x145
