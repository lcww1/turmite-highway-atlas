import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x362 166 0xc00000000100200300000100000000100200000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000100000100000000100200300400500600700000000000000100000000000000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 2779
#last_grid gridRef13x362 runRef13x362

namespace Ref13x362
def rule := Lift.literal 165 [11, 24, 37, 50, 63, 78, 80, 81, 82, 83, 85, 86, 87, 88, 96, 97, 99, 101, 117, 130, 143, 153, 156, 157, 159, 163, 164]
def split : Second.Split 11 := ⟨3,0,2,5,9,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(6,-20),.east⟩
def schedule := 0xc00000000100200300000100000000100200000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f00000100000100000000100200300400500600700000000000000100000000000000100000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[11, 24, 37, 50, 63, 78, 80, 81, 82, 83, 85, 86, 87, 88, 96, 97, 99, 101, 117, 130, 143, 153, 156, 157, 159, 163, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=165) (rs:=[11, 24, 37, 50, 63, 78, 80, 81, 82, 83, 85, 86, 87, 88, 96, 97, 99, 101, 117, 130, 143, 153, 156, 157, 159, 163, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 2779 (start 21) gridRef13x362 := runRef13x362

theorem grid : Lift.gate 166 15 21 frame split 31844
    (Carrier.stop 166 schedule gridRef13x362) = true := by decide +kernel

theorem entered : Lift.Entry rule 31844 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-23,30,35⟩ 165 21 31844
    (Carrier.stop 166 schedule gridRef13x362) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31844 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31844 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [11, 24, 37, 50, 63, 78, 80, 81, 82, 83, 85, 86, 87, 88, 96, 97, 99, 101, 117, 130, 143, 153, 156, 157, 159, 163, 164]

theorem transferred : RawEntry witness split 31844 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31844 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31844 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=31844) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31844+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=31844) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31844 frame ∧
      Highway (fun i => orbit v (31844+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x362
