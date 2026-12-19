import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x322 155 0xc00d00e00000100200000100000000000000100000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300000100200300400000100200300000000000100200300400500000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 16 "" 16384 3462
#last_grid gridRef13x322 runRef13x322

namespace Ref13x322
def rule := Lift.literal 154 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 88, 89, 90, 94, 99, 103, 104, 105, 117, 130, 131, 133, 141, 143, 144, 145, 146, 148, 151]
def split : Second.Split 11 := ⟨6,3,1,2,6,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xc00d00e00000100200000100000000000000100000100200300400500600700000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300000100200300400000100200300000000000100200300400500000100000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 155 schedule :=
  Lift.checked (k:=154) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 88, 89, 90, 94, 99, 103, 104, 105, 117, 130, 131, 133, 141, 143, 144, 145, 146, 148, 151]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=154) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 88, 89, 90, 94, 99, 103, 104, 105, 117, 130, 131, 133, 141, 143, 144, 145, 146, 148, 151]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 155 schedule 3462 (start 16) gridRef13x322 := runRef13x322

theorem grid : Lift.gate 155 20 16 frame split 37434
    (Carrier.stop 155 schedule gridRef13x322) = true := by decide +kernel

theorem entered : Lift.Entry rule 37434 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-17,35,36⟩ 154 16 37434
    (Carrier.stop 155 schedule gridRef13x322) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 37434 ≤ 154 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 37434 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 151 [11, 24, 37, 50, 63, 75, 76, 77, 80, 82, 88, 89, 90, 94, 99, 103, 104, 105, 117, 130, 131, 133, 141, 143, 144, 145, 146, 148, 151]

theorem transferred : RawEntry witness split 37434 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 37434 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 37434 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=37434) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (37434+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=37434) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 154 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 37434 frame ∧
      Highway (fun i => orbit v (37434+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=154) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x322
