import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x241 195 0xc00000100200300400500000000000000000000100000000000100200000100200300000100200000100000100200000100000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1874
#last_grid gridRef13x241 runRef13x241

namespace Ref13x241
def rule := Lift.literal 194 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 154, 156, 161, 163, 166, 168, 171, 175, 178, 179, 180, 182, 183, 184, 185, 186, 187, 193]
def split : Second.Split 11 := ⟨6,9,10,2,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xc00000100200300400500000000000000000000100000000000100200000100200300000100200000100000100200000100000100200300400000100000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 154, 156, 161, 163, 166, 168, 171, 175, 178, 179, 180, 182, 183, 184, 185, 186, 187, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=194) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 154, 156, 161, 163, 166, 168, 171, 175, 178, 179, 180, 182, 183, 184, 185, 186, 187, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 1874 (start 11) gridRef13x241 := runRef13x241

theorem grid : Lift.gate 195 20 11 frame split 20834
    (Carrier.stop 195 schedule gridRef13x241) = true := by decide +kernel

theorem entered : Lift.Entry rule 20834 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,30,26⟩ 194 11 20834
    (Carrier.stop 195 schedule gridRef13x241) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 20834 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 20834 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 154, 156, 161, 163, 166, 168, 171, 175, 178, 179, 180, 182, 183, 184, 185, 186, 187, 193]

theorem transferred : RawEntry witness split 20834 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 20834 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 20834 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20834) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (20834+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=20834) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 20834 frame ∧
      Highway (fun i => orbit v (20834+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x241
