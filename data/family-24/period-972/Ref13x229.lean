import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x229 134 0xc00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000100000000100000000000100200300400000100200300400000000000100200000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 3047
#last_grid gridRef13x229 runRef13x229

namespace Ref13x229
def rule := Lift.literal 133 [11, 24, 37, 50, 63, 76, 80, 83, 84, 85, 90, 95, 96, 97, 99, 100, 102, 103, 104, 117, 130]
def split : Second.Split 11 := ⟨1,9,1,7,0,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,23),.west⟩
def schedule := 0xc00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000100000000100000000000100200300400000100200300400000000000100200000100200300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 134 schedule :=
  Lift.checked (k:=133) (rs:=[11, 24, 37, 50, 63, 76, 80, 83, 84, 85, 90, 95, 96, 97, 99, 100, 102, 103, 104, 117, 130]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=133) (rs:=[11, 24, 37, 50, 63, 76, 80, 83, 84, 85, 90, 95, 96, 97, 99, 100, 102, 103, 104, 117, 130]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 134 schedule 3047 (start 20) gridRef13x229 := runRef13x229

theorem grid : Lift.gate 134 15 20 frame split 33950
    (Carrier.stop 134 schedule gridRef13x229) = true := by decide +kernel

theorem entered : Lift.Entry rule 33950 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-10,34,37⟩ 133 20 33950
    (Carrier.stop 134 schedule gridRef13x229) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33950 ≤ 133 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33950 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 80, 83, 84, 85, 90, 95, 96, 97, 99, 100, 102, 103, 104]

theorem transferred : RawEntry witness split 33950 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33950 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33950 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33950) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33950+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33950) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 133 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33950 frame ∧
      Highway (fun i => orbit v (33950+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=133) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x229
