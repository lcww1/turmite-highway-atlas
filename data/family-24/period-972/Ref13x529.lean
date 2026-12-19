import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x529 175 0xc00d00e00000100000000100200300000000000100000000100000000000000000000100200300000000000100200000000100000100000100200000000100200300400000000100200000100000000000100200300000100200300400500600700800900a00b00000000000100000100000100200000100000100000000100000000000100200300400500000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 2471
#last_grid gridRef13x529 runRef13x529

namespace Ref13x529
def rule := Lift.literal 174 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 87, 88, 89, 91, 92, 94, 96, 99, 101, 103, 104, 105, 117, 121, 122, 123, 125, 128, 129, 134, 135, 138, 140, 142, 143, 146, 147, 148, 152, 153, 154, 155, 156, 157, 159, 160, 162, 163, 164, 168, 169, 171]
def split : Second.Split 11 := ⟨4,5,10,4,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xc00d00e00000100000000100200300000000000100000000100000000000000000000100200300000000000100200000000100000100000100200000000100200300400000000100200000100000000000100200300000100200300400500600700800900a00b00000000000100000100000100200000100000100000000100000000000100200300400500000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 87, 88, 89, 91, 92, 94, 96, 99, 101, 103, 104, 105, 117, 121, 122, 123, 125, 128, 129, 134, 135, 138, 140, 142, 143, 146, 147, 148, 152, 153, 154, 155, 156, 157, 159, 160, 162, 163, 164, 168, 169, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=174) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 87, 88, 89, 91, 92, 94, 96, 99, 101, 103, 104, 105, 117, 121, 122, 123, 125, 128, 129, 134, 135, 138, 140, 142, 143, 146, 147, 148, 152, 153, 154, 155, 156, 157, 159, 160, 162, 163, 164, 168, 169, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 2471 (start 12) gridRef13x529 := runRef13x529

theorem grid : Lift.gate 175 21 12 frame split 27236
    (Carrier.stop 175 schedule gridRef13x529) = true := by decide +kernel

theorem entered : Lift.Entry rule 27236 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-15,28,34⟩ 174 12 27236
    (Carrier.stop 175 schedule gridRef13x529) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27236 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27236 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 87, 88, 89, 91, 92, 94, 96, 99, 101, 103, 104, 105, 117, 121, 122, 123, 125, 128, 129, 134, 135, 138, 140, 142, 143, 146, 147, 148, 152, 153, 154, 155, 156, 157, 159, 160, 162, 163, 164, 168, 169, 171]

theorem transferred : RawEntry witness split 27236 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27236 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27236 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27236) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27236+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=27236) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27236 frame ∧
      Highway (fun i => orbit v (27236+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x529
