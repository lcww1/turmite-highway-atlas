import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x361 197 0xc00d00000000000100200000000100200300000100200000100000100000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000000100000100000000000100200000000100000000100200000100200300000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 6081
#last_grid gridRef13x361 runRef13x361

namespace Ref13x361
def rule := Lift.literal 196 [11, 24, 37, 50, 63, 75, 80, 84, 87, 88, 90, 91, 94, 95, 96, 98, 100, 101, 104, 105, 117, 130, 143, 156, 169, 177, 179, 181, 184, 188, 189, 192, 193, 194]
def split : Second.Split 11 := ⟨3,0,1,5,9,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(29,16),.north⟩
def schedule := 0xc00d00000000000100200000000100200300000100200000100000100000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000000100000100000000000100200000000100000000100200000100200300000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[11, 24, 37, 50, 63, 75, 80, 84, 87, 88, 90, 91, 94, 95, 96, 98, 100, 101, 104, 105, 117, 130, 143, 156, 169, 177, 179, 181, 184, 188, 189, 192, 193, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=196) (rs:=[11, 24, 37, 50, 63, 75, 80, 84, 87, 88, 90, 91, 94, 95, 96, 98, 100, 101, 104, 105, 117, 130, 143, 156, 169, 177, 179, 181, 184, 188, 189, 192, 193, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 6081 (start 21) gridRef13x361 := runRef13x361

theorem grid : Lift.gate 197 15 21 frame split 61377
    (Carrier.stop 197 schedule gridRef13x361) = true := by decide +kernel

theorem entered : Lift.Entry rule 61377 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,50,39⟩ 196 21 61377
    (Carrier.stop 197 schedule gridRef13x361) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61377 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61377 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [11, 24, 37, 50, 63, 75, 80, 84, 87, 88, 90, 91, 94, 95, 96, 98, 100, 101, 104, 105, 117, 130, 143, 156, 169, 177, 179, 181, 184, 188, 189, 192, 193, 194]

theorem transferred : RawEntry witness split 61377 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61377 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61377 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=61377) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61377+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=61377) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61377 frame ∧
      Highway (fun i => orbit v (61377+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x361
