import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x001 153 0xc00d00e00000000100200300000100200300000000000000100000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000100000100200000100000100000000100000000000100200300400500000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 1871
#last_grid gridRef13x001 runRef13x001

namespace Ref13x001
def rule := Lift.literal 152 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 87, 88, 89, 91, 92, 94, 96, 99, 101, 103, 104, 105, 117, 130, 135, 137, 138, 139, 140, 144, 148, 149]
def split : Second.Split 11 := ⟨8,9,10,0,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xc00d00e00000000100200300000100200300000000000000100000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100000100000100200000100000100000000100000000000100200300400500000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 153 schedule :=
  Lift.checked (k:=152) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 87, 88, 89, 91, 92, 94, 96, 99, 101, 103, 104, 105, 117, 130, 135, 137, 138, 139, 140, 144, 148, 149]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=152) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 87, 88, 89, 91, 92, 94, 96, 99, 101, 103, 104, 105, 117, 130, 135, 137, 138, 139, 140, 144, 148, 149]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 153 schedule 1871 (start 12) gridRef13x001 := runRef13x001

theorem grid : Lift.gate 153 19 12 frame split 21800
    (Carrier.stop 153 schedule gridRef13x001) = true := by decide +kernel

theorem entered : Lift.Entry rule 21800 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-13,28,27⟩ 152 12 21800
    (Carrier.stop 153 schedule gridRef13x001) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 21800 ≤ 152 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 21800 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 149 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 87, 88, 89, 91, 92, 94, 96, 99, 101, 103, 104, 105, 117, 130, 135, 137, 138, 139, 140, 144, 148, 149]

theorem transferred : RawEntry witness split 21800 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 21800 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 21800 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21800) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (21800+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=21800) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 152 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 21800 frame ∧
      Highway (fun i => orbit v (21800+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=152) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x001
