import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x020 200 0xd00000100000000100000000100200000000000100200000100000100200300400000000100000000100200000100000100200300000000000000000000100200300000100000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 5695
#last_grid gridRef14x020 runRef14x020

namespace Ref14x020
def rule := Lift.literal 199 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 155, 159, 160, 161, 162, 163, 164, 168, 170, 173, 174, 176, 177, 182, 184, 187, 188, 189, 192, 193, 195, 196, 198]
def split : Second.Split 12 := ⟨0,1,7,9,9,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00000100000000100000000100200000000000100200000100000100200300400000000100000000100200000100000100200300000000000000000000100200300000100000000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 155, 159, 160, 161, 162, 163, 164, 168, 170, 173, 174, 176, 177, 182, 184, 187, 188, 189, 192, 193, 195, 196, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=199) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 155, 159, 160, 161, 162, 163, 164, 168, 170, 173, 174, 176, 177, 182, 184, 187, 188, 189, 192, 193, 195, 196, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 5695 (start 16) gridRef14x020 := runRef14x020

theorem grid : Lift.gate 200 13 16 frame split 41379
    (Carrier.stop 200 schedule gridRef14x020) = true := by decide +kernel

theorem entered : Lift.Entry rule 41379 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,33,30⟩ 199 16 41379
    (Carrier.stop 200 schedule gridRef14x020) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41379 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41379 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 153, 155, 159, 160, 161, 162, 163, 164, 168, 170, 173, 174, 176, 177, 182, 184, 187, 188, 189, 192, 193, 195, 196, 198]

theorem transferred : RawEntry witness split 41379 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41379 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41379 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=41379) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41379+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=41379) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41379 frame ∧
      Highway (fun i => orbit v (41379+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x020
