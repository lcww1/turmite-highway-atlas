import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x216 177 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000000100200300400500600000100200000000100200300000100000100200300000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 4282
#last_grid gridRef13x216 runRef13x216

namespace Ref13x216
def rule := Lift.literal 176 [11, 24, 37, 50, 63, 75, 76, 79, 83, 85, 89, 90, 93, 100, 101, 102, 103, 104, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨7,1,11,1,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,8),.west⟩
def schedule := 0xc00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000000100200300400500600000100200000000100200300000100000100200300000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 177 schedule :=
  Lift.checked (k:=176) (rs:=[11, 24, 37, 50, 63, 75, 76, 79, 83, 85, 89, 90, 93, 100, 101, 102, 103, 104, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=176) (rs:=[11, 24, 37, 50, 63, 75, 76, 79, 83, 85, 89, 90, 93, 100, 101, 102, 103, 104, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 177 schedule 4282 (start 17) gridRef13x216 := runRef13x216

theorem grid : Lift.gate 177 14 17 frame split 46168
    (Carrier.stop 177 schedule gridRef13x216) = true := by decide +kernel

theorem entered : Lift.Entry rule 46168 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-28,33,39⟩ 176 17 46168
    (Carrier.stop 177 schedule gridRef13x216) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46168 ≤ 176 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46168 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 79, 83, 85, 89, 90, 93, 100, 101, 102, 103, 104]

theorem transferred : RawEntry witness split 46168 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46168 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46168 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=46168) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46168+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=46168) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 176 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46168 frame ∧
      Highway (fun i => orbit v (46168+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=176) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x216
