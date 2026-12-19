import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x251 153 0xc00d00e00f01001101201301400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100000100200300400500600000000100000000100000100200000000000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 41 "" 16384 7229
#last_grid gridRef13x251 runRef13x251

namespace Ref13x251
def rule := Lift.literal 152 [11, 24, 37, 50, 63, 78, 81, 82, 83, 84, 87, 89, 90, 92, 93, 100, 102, 104, 105, 117, 130, 143]
def split : Second.Split 11 := ⟨6,9,0,2,0,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-34,1),.south⟩
def schedule := 0xc00d00e00f01001101201301400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000100000100200300400500600000000100000000100000100200000000000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 153 schedule :=
  Lift.checked (k:=152) (rs:=[11, 24, 37, 50, 63, 78, 81, 82, 83, 84, 87, 89, 90, 92, 93, 100, 102, 104, 105, 117, 130, 143]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=152) (rs:=[11, 24, 37, 50, 63, 78, 81, 82, 83, 84, 87, 89, 90, 92, 93, 100, 102, 104, 105, 117, 130, 143]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 153 schedule 7229 (start 41) gridRef13x251 := runRef13x251

theorem grid : Lift.gate 153 24 41 frame split 68107
    (Carrier.stop 153 schedule gridRef13x251) = true := by decide +kernel

theorem entered : Lift.Entry rule 68107 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-37,-11,53,37⟩ 152 41 68107
    (Carrier.stop 153 schedule gridRef13x251) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 68107 ≤ 152 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 68107 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 78, 81, 82, 83, 84, 87, 89, 90, 92, 93, 100, 102, 104, 105]

theorem transferred : RawEntry witness split 68107 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 68107 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 68107 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=68107) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (68107+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=68107) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 152 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 68107 frame ∧
      Highway (fun i => orbit v (68107+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=152) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x251
