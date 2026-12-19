import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x482 165 0xc00d00e00f01000000000100000000100200000000000100000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000100000100000000100200300400500600700000000000000100000000000000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 3151
#last_grid gridRef13x482 runRef13x482

namespace Ref13x482
def rule := Lift.literal 164 [11, 24, 37, 50, 63, 78, 80, 81, 82, 83, 85, 86, 87, 88, 96, 97, 99, 101, 117, 130, 143, 148, 150, 151, 152, 155, 156, 158, 159]
def split : Second.Split 11 := ⟨4,0,2,4,9,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(6,-20),.east⟩
def schedule := 0xc00d00e00f01000000000100000000100200000000000100000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000100000100000000100200300400500600700000000000000100000000000000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 165 schedule :=
  Lift.checked (k:=164) (rs:=[11, 24, 37, 50, 63, 78, 80, 81, 82, 83, 85, 86, 87, 88, 96, 97, 99, 101, 117, 130, 143, 148, 150, 151, 152, 155, 156, 158, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=164) (rs:=[11, 24, 37, 50, 63, 78, 80, 81, 82, 83, 85, 86, 87, 88, 96, 97, 99, 101, 117, 130, 143, 148, 150, 151, 152, 155, 156, 158, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 165 schedule 3151 (start 23) gridRef13x482 := runRef13x482

theorem grid : Lift.gate 165 15 23 frame split 35188
    (Carrier.stop 165 schedule gridRef13x482) = true := by decide +kernel

theorem entered : Lift.Entry rule 35188 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-23,30,39⟩ 164 23 35188
    (Carrier.stop 165 schedule gridRef13x482) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35188 ≤ 164 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35188 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [11, 24, 37, 50, 63, 78, 80, 81, 82, 83, 85, 86, 87, 88, 96, 97, 99, 101, 117, 130, 143, 148, 150, 151, 152, 155, 156, 158, 159]

theorem transferred : RawEntry witness split 35188 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35188 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35188 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=35188) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35188+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=35188) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 164 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35188 frame ∧
      Highway (fun i => orbit v (35188+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=164) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x482
