import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x488 179 0xd00000000100200300000000000000000100200000100000100000000100200300400000000000000100000100000100000100000000100200300000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 12 "" 16384 3557
#last_grid gridRef14x488 runRef14x488

namespace Ref14x488
def rule := Lift.literal 178 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 143, 144, 146, 148, 150, 152, 153, 154, 155, 160, 161, 163, 165, 168, 169, 170, 171, 172, 176, 177]
def split : Second.Split 12 := ⟨3,4,7,6,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000000100200300000000000000000100200000100000100000000100200300400000000000000100000100000100000100000000100200300000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 143, 144, 146, 148, 150, 152, 153, 154, 155, 160, 161, 163, 165, 168, 169, 170, 171, 172, 176, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=178) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 143, 144, 146, 148, 150, 152, 153, 154, 155, 160, 161, 163, 165, 168, 169, 170, 171, 172, 176, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 3557 (start 12) gridRef14x488 := runRef14x488

theorem grid : Lift.gate 179 13 12 frame split 28871
    (Carrier.stop 179 schedule gridRef14x488) = true := by decide +kernel

theorem entered : Lift.Entry rule 28871 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-18,27,26⟩ 178 12 28871
    (Carrier.stop 179 schedule gridRef14x488) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28871 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28871 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 143, 144, 146, 148, 150, 152, 153, 154, 155, 160, 161, 163, 165, 168, 169, 170, 171, 172, 176, 177]

theorem transferred : RawEntry witness split 28871 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28871 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28871 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=28871) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28871+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=28871) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28871 frame ∧
      Highway (fun i => orbit v (28871+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x488
