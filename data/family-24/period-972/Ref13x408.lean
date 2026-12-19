import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x408 128 0xc00000100000000000000000100000000100000100200300000000000100200300400000000000100200300000000000100200000100200300000100200300400500000000100000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 2125
#last_grid gridRef13x408 runRef13x408

namespace Ref13x408
def rule := Lift.literal 127 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 89, 93, 96, 97, 98, 102, 103, 104, 109, 110, 111, 115, 117, 118, 120, 121, 122, 123, 124, 126]
def split : Second.Split 11 := ⟨5,5,11,3,4,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00000100000000000000000100000000100000100200300000000000100200300400000000000100200300000000000100200000100200300000100200300400500000000100000000100000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 128 schedule :=
  Lift.checked (k:=127) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 89, 93, 96, 97, 98, 102, 103, 104, 109, 110, 111, 115, 117, 118, 120, 121, 122, 123, 124, 126]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=127) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 89, 93, 96, 97, 98, 102, 103, 104, 109, 110, 111, 115, 117, 118, 120, 121, 122, 123, 124, 126]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 128 schedule 2125 (start 12) gridRef13x408 := runRef13x408

theorem grid : Lift.gate 128 13 12 frame split 22179
    (Carrier.stop 128 schedule gridRef13x408) = true := by decide +kernel

theorem entered : Lift.Entry rule 22179 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,26,30⟩ 127 12 22179
    (Carrier.stop 128 schedule gridRef13x408) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 22179 ≤ 127 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 22179 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 126 [11, 24, 37, 50, 63, 75, 76, 77, 79, 80, 82, 83, 89, 93, 96, 97, 98, 102, 103, 104, 109, 110, 111, 115, 117, 118, 120, 121, 122, 123, 124, 126]

theorem transferred : RawEntry witness split 22179 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 22179 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 22179 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=22179) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (22179+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=22179) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 127 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 22179 frame ∧
      Highway (fun i => orbit v (22179+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=127) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x408
