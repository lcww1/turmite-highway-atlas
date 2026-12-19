import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x117 185 0xc00d00e00f01001101201301401501601701801901a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300000100200000000000000100000100000100000100200000000100200300000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 16 "" 16384 5897
#last_grid gridRef13x117 runRef13x117

namespace Ref13x117
def rule := Lift.literal 184 [11, 24, 37, 50, 63, 80, 81, 85, 86, 89, 91, 93, 95, 96, 97, 98, 101, 105, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨0,9,9,8,0,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,-20),.east⟩
def schedule := 0xc00d00e00f01001101201301401501601701801901a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300000100200000000000000100000100000100000100200000000100200300000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[11, 24, 37, 50, 63, 80, 81, 85, 86, 89, 91, 93, 95, 96, 97, 98, 101, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=184) (rs:=[11, 24, 37, 50, 63, 80, 81, 85, 86, 89, 91, 93, 95, 96, 97, 98, 101, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 5897 (start 16) gridRef13x117 := runRef13x117

theorem grid : Lift.gate 185 15 16 frame split 57240
    (Carrier.stop 185 schedule gridRef13x117) = true := by decide +kernel

theorem entered : Lift.Entry rule 57240 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-23,29,48⟩ 184 16 57240
    (Carrier.stop 185 schedule gridRef13x117) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57240 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57240 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 80, 81, 85, 86, 89, 91, 93, 95, 96, 97, 98, 101, 105]

theorem transferred : RawEntry witness split 57240 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57240 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57240 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=57240) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57240+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=57240) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57240 frame ∧
      Highway (fun i => orbit v (57240+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x117
