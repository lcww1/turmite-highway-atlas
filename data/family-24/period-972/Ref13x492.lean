import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x492 130 0xc00d00e00f01001101201301401501601700000100200300400500600700800900a00b00000100200300000000000000000000100000100000000000100200000000100200300400500600000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 11 "" 16384 1647
#last_grid gridRef13x492 runRef13x492

namespace Ref13x492
def rule := Lift.literal 129 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 86, 87, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 105, 117]
def split : Second.Split 11 := ⟨4,8,11,4,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00e00f01001101201301401501601700000100200300400500600700800900a00b00000100200300000000000000000000100000100000000000100200000000100200300400500600000000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 130 schedule :=
  Lift.checked (k:=129) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 86, 87, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 105, 117]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=129) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 86, 87, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 105, 117]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 130 schedule 1647 (start 11) gridRef13x492 := runRef13x492

theorem grid : Lift.gate 130 13 11 frame split 17231
    (Carrier.stop 130 schedule gridRef13x492) = true := by decide +kernel

theorem entered : Lift.Entry rule 17231 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-18,21,26⟩ 129 11 17231
    (Carrier.stop 130 schedule gridRef13x492) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 17231 ≤ 129 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 17231 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 78, 79, 86, 87, 90, 91, 92, 94, 96, 97, 98, 99, 100, 101, 105]

theorem transferred : RawEntry witness split 17231 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 17231 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 17231 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=17231) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (17231+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=17231) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 129 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 17231 frame ∧
      Highway (fun i => orbit v (17231+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=129) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x492
