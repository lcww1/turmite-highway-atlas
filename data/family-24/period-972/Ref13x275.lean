import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x275 157 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200000000000100000100200000000000000100000000000100000100200000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 16 "" 16384 7810
#last_grid gridRef13x275 runRef13x275

namespace Ref13x275
def rule := Lift.literal 156 [11, 24, 37, 50, 63, 75, 80, 83, 85, 86, 87, 89, 90, 91, 92, 95, 97, 98, 99, 102, 104, 117, 130, 143]
def split : Second.Split 11 := ⟨2,2,11,6,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-24),.south⟩
def schedule := 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200000000000100000100200000000000000100000000000100000100200000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 157 schedule :=
  Lift.checked (k:=156) (rs:=[11, 24, 37, 50, 63, 75, 80, 83, 85, 86, 87, 89, 90, 91, 92, 95, 97, 98, 99, 102, 104, 117, 130, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=156) (rs:=[11, 24, 37, 50, 63, 75, 80, 83, 85, 86, 87, 89, 90, 91, 92, 95, 97, 98, 99, 102, 104, 117, 130, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 157 schedule 7810 (start 16) gridRef13x275 := runRef13x275

theorem grid : Lift.gate 157 13 16 frame split 71585
    (Carrier.stop 157 schedule gridRef13x275) = true := by decide +kernel

theorem entered : Lift.Entry rule 71585 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-25,46,46⟩ 156 16 71585
    (Carrier.stop 157 schedule gridRef13x275) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 71585 ≤ 156 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 71585 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 80, 83, 85, 86, 87, 89, 90, 91, 92, 95, 97, 98, 99, 102, 104]

theorem transferred : RawEntry witness split 71585 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 71585 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 71585 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=71585) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (71585+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=71585) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 156 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 71585 frame ∧
      Highway (fun i => orbit v (71585+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=156) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x275
