import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x373 161 0xc00d00e00f01001100000100000000000000100000000000100000100200300000000000100000100000100200300000000000000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400000100200300400000000100000100000100000100000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 14 "" 16384 3358
#last_grid gridRef13x373 runRef13x373

namespace Ref13x373
def rule := Lift.literal 160 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 127, 128, 129, 133, 135, 137, 138, 139, 143, 145, 146, 147, 149, 150, 151, 152, 154]
def split : Second.Split 11 := ⟨3,1,1,5,8,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xc00d00e00f01001100000100000000000000100000000000100000100200300000000000100000100000100200300000000000000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400000100200300400000000100000100000100000100000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 127, 128, 129, 133, 135, 137, 138, 139, 143, 145, 146, 147, 149, 150, 151, 152, 154]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=160) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 127, 128, 129, 133, 135, 137, 138, 139, 143, 145, 146, 147, 149, 150, 151, 152, 154]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 3358 (start 14) gridRef13x373 := runRef13x373

theorem grid : Lift.gate 161 18 14 frame split 33850
    (Carrier.stop 161 schedule gridRef13x373) = true := by decide +kernel

theorem entered : Lift.Entry rule 33850 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-15,33,31⟩ 160 14 33850
    (Carrier.stop 161 schedule gridRef13x373) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33850 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33850 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 154 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 127, 128, 129, 133, 135, 137, 138, 139, 143, 145, 146, 147, 149, 150, 151, 152, 154]

theorem transferred : RawEntry witness split 33850 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33850 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33850 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33850) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33850+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33850) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33850 frame ∧
      Highway (fun i => orbit v (33850+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x373
