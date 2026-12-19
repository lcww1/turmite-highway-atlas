import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x146 160 0xc00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000100200000000100000100000100200300000100000100000000100200000100200300400000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 16 "" 16384 2062
#last_grid gridRef13x146 runRef13x146

namespace Ref13x146
def rule := Lift.literal 159 [11, 24, 37, 50, 63, 75, 76, 81, 84, 85, 87, 89, 93, 95, 97, 98, 101, 102, 103, 104, 117, 130, 143, 156]
def split : Second.Split 11 := ⟨7,7,9,1,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-10),.south⟩
def schedule := 0xc00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000100200000000100000100000100200300000100000100000000100200000100200300400000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 160 schedule :=
  Lift.checked (k:=159) (rs:=[11, 24, 37, 50, 63, 75, 76, 81, 84, 85, 87, 89, 93, 95, 97, 98, 101, 102, 103, 104, 117, 130, 143, 156]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=159) (rs:=[11, 24, 37, 50, 63, 75, 76, 81, 84, 85, 87, 89, 93, 95, 97, 98, 101, 102, 103, 104, 117, 130, 143, 156]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 160 schedule 2062 (start 16) gridRef13x146 := runRef13x146

theorem grid : Lift.gate 160 13 16 frame split 24037
    (Carrier.stop 160 schedule gridRef13x146) = true := by decide +kernel

theorem entered : Lift.Entry rule 24037 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-11,24,29⟩ 159 16 24037
    (Carrier.stop 160 schedule gridRef13x146) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 24037 ≤ 159 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 24037 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 81, 84, 85, 87, 89, 93, 95, 97, 98, 101, 102, 103, 104]

theorem transferred : RawEntry witness split 24037 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 24037 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 24037 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=24037) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (24037+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=24037) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 159 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 24037 frame ∧
      Highway (fun i => orbit v (24037+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=159) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x146
