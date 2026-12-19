import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x483 226 0xc00d00e00000000000100200000100200300000100000000000000100000000100200000100200000100200300000100200300000100200300400500000100200300000000000100200000000100000000000000100200300400000100000000100200300400500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 22 "" 16384 6090
#last_grid gridRef13x483 runRef13x483

namespace Ref13x483
def rule := Lift.literal 225 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 162, 163, 165, 170, 171, 172, 173, 175, 176, 179, 180, 181, 185, 191, 195, 199, 202, 205, 206, 208, 209, 210, 211, 213, 217, 220, 221, 222]
def split : Second.Split 11 := ⟨4,0,3,4,9,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-13),.east⟩
def schedule := 0xc00d00e00000000000100200000100200300000100000000000000100000000100200000100200000100200300000100200300000100200300400500000100200300000000000100200000000100000000000000100200300400000100000000100200300400500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 162, 163, 165, 170, 171, 172, 173, 175, 176, 179, 180, 181, 185, 191, 195, 199, 202, 205, 206, 208, 209, 210, 211, 213, 217, 220, 221, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=225) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 162, 163, 165, 170, 171, 172, 173, 175, 176, 179, 180, 181, 185, 191, 195, 199, 202, 205, 206, 208, 209, 210, 211, 213, 217, 220, 221, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 6090 (start 22) gridRef13x483 := runRef13x483

theorem grid : Lift.gate 226 19 22 frame split 55162
    (Carrier.stop 226 schedule gridRef13x483) = true := by decide +kernel

theorem entered : Lift.Entry rule 55162 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-20,35,41⟩ 225 22 55162
    (Carrier.stop 226 schedule gridRef13x483) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55162 ≤ 225 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55162 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 162, 163, 165, 170, 171, 172, 173, 175, 176, 179, 180, 181, 185, 191, 195, 199, 202, 205, 206, 208, 209, 210, 211, 213, 217, 220, 221, 222]

theorem transferred : RawEntry witness split 55162 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55162 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55162 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=55162) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55162+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=55162) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 225 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55162 frame ∧
      Highway (fun i => orbit v (55162+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=225) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x483
