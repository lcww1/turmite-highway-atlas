import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x228 174 0xc00d00e00f00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000100200000000000000100200300400000100000000000000000000100000100200300400000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 2721
#last_grid gridRef13x228 runRef13x228

namespace Ref13x228
def rule := Lift.literal 173 [11, 24, 37, 50, 63, 77, 82, 84, 85, 86, 87, 88, 89, 91, 96, 97, 98, 99, 102, 103, 104, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨7,0,11,1,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,23),.west⟩
def schedule := 0xc00d00e00f00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000100200000000000000100200300400000100000000000000000000100000100200300400000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[11, 24, 37, 50, 63, 77, 82, 84, 85, 86, 87, 88, 89, 91, 96, 97, 98, 99, 102, 103, 104, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=173) (rs:=[11, 24, 37, 50, 63, 77, 82, 84, 85, 86, 87, 88, 89, 91, 96, 97, 98, 99, 102, 103, 104, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 2721 (start 15) gridRef13x228 := runRef13x228

theorem grid : Lift.gate 174 14 15 frame split 29962
    (Carrier.stop 174 schedule gridRef13x228) = true := by decide +kernel

theorem entered : Lift.Entry rule 29962 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-10,28,36⟩ 173 15 29962
    (Carrier.stop 174 schedule gridRef13x228) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29962 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29962 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 77, 82, 84, 85, 86, 87, 88, 89, 91, 96, 97, 98, 99, 102, 103, 104]

theorem transferred : RawEntry witness split 29962 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29962 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29962 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=29962) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29962+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=29962) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29962 frame ∧
      Highway (fun i => orbit v (29962+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x228
