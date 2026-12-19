import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x377 180 0xc00000000100000100000000000000000100000100000000100000100000000100200000100000100000000000000100000000100000100200000100200000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 18 "" 16384 6720
#last_grid gridRef13x377 runRef13x377

namespace Ref13x377
def rule := Lift.literal 179 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 144, 146, 147, 149, 150, 151, 152, 154, 156, 159, 160, 162, 164, 165, 167, 169, 170, 171, 172, 173, 175, 177, 178]
def split : Second.Split 11 := ⟨5,8,6,3,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00000000100000100000000000000000100000100000000100000100000000100200000100000100000000000000100000000100000100200000100200000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 144, 146, 147, 149, 150, 151, 152, 154, 156, 159, 160, 162, 164, 165, 167, 169, 170, 171, 172, 173, 175, 177, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=179) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 144, 146, 147, 149, 150, 151, 152, 154, 156, 159, 160, 162, 164, 165, 167, 169, 170, 171, 172, 173, 175, 177, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 6720 (start 18) gridRef13x377 := runRef13x377

theorem grid : Lift.gate 180 13 18 frame split 42669
    (Carrier.stop 180 schedule gridRef13x377) = true := by decide +kernel

theorem entered : Lift.Entry rule 42669 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-19,34,31⟩ 179 18 42669
    (Carrier.stop 180 schedule gridRef13x377) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42669 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42669 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 144, 146, 147, 149, 150, 151, 152, 154, 156, 159, 160, 162, 164, 165, 167, 169, 170, 171, 172, 173, 175, 177, 178]

theorem transferred : RawEntry witness split 42669 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42669 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42669 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=42669) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42669+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=42669) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42669 frame ∧
      Highway (fun i => orbit v (42669+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x377
