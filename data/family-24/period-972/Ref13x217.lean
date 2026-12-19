import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x217 152 0xc00d00e00f01001101201300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000100000000100200300400500000100200300400000100000100000000100000100000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 3729
#last_grid gridRef13x217 runRef13x217

namespace Ref13x217
def rule := Lift.literal 151 [11, 24, 37, 50, 63, 75, 76, 79, 81, 83, 84, 86, 88, 93, 99, 100, 102, 103, 104, 117, 130, 143]
def split : Second.Split 11 := ⟨7,1,10,1,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,2),.north⟩
def schedule := 0xc00d00e00f01001101201300000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000100000000100200300400500000100200300400000100000100000000100000100000100200000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 152 schedule :=
  Lift.checked (k:=151) (rs:=[11, 24, 37, 50, 63, 75, 76, 79, 81, 83, 84, 86, 88, 93, 99, 100, 102, 103, 104, 117, 130, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=151) (rs:=[11, 24, 37, 50, 63, 75, 76, 79, 81, 83, 84, 86, 88, 93, 99, 100, 102, 103, 104, 117, 130, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 152 schedule 3729 (start 22) gridRef13x217 := runRef13x217

theorem grid : Lift.gate 152 21 22 frame split 41977
    (Carrier.stop 152 schedule gridRef13x217) = true := by decide +kernel

theorem entered : Lift.Entry rule 41977 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-24,45,36⟩ 151 22 41977
    (Carrier.stop 152 schedule gridRef13x217) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41977 ≤ 151 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41977 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 79, 81, 83, 84, 86, 88, 93, 99, 100, 102, 103, 104]

theorem transferred : RawEntry witness split 41977 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41977 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41977 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=41977) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41977+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=41977) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 151 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41977 frame ∧
      Highway (fun i => orbit v (41977+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=151) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x217
