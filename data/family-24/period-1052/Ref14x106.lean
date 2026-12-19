import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x106 189 0xd00e00f00000000000000100200300000000100200000100200000100000000100000000000000000100000100000100200000100000000100000100200300000100200000100000000100000000100200000100200300400000000000100200300000000100200300400500600700800900000000000000100200300400500600700800900000000100000100000100200300400000100200000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 9089
#last_grid gridRef14x106 runRef14x106

namespace Ref14x106
def rule := Lift.literal 188 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 89, 94, 96, 98, 99, 109, 110, 111, 112, 122, 123, 127, 128, 129, 134, 137, 138, 140, 141, 143, 146, 150, 152, 153, 155, 158, 160, 162, 163, 164, 165, 166, 168, 169, 171, 174, 177, 178, 182, 183, 184, 185]
def split : Second.Split 12 := ⟨0,8,2,9,2,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,-13),.south⟩
def schedule := 0xd00e00f00000000000000100200300000000100200000100200000100000000100000000000000000100000100000100200000100000000100000100200300000100200000100000000100000000100200000100200300400000000000100200300000000100200300400500600700800900000000000000100200300400500600700800900000000100000100000100200300400000100200000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 89, 94, 96, 98, 99, 109, 110, 111, 112, 122, 123, 127, 128, 129, 134, 137, 138, 140, 141, 143, 146, 150, 152, 153, 155, 158, 160, 162, 163, 164, 165, 166, 168, 169, 171, 174, 177, 178, 182, 183, 184, 185]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=188) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 89, 94, 96, 98, 99, 109, 110, 111, 112, 122, 123, 127, 128, 129, 134, 137, 138, 140, 141, 143, 146, 150, 152, 153, 155, 158, 160, 162, 163, 164, 165, 166, 168, 169, 171, 174, 177, 178, 182, 183, 184, 185]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 9089 (start 20) gridRef14x106 := runRef14x106

theorem grid : Lift.gate 189 14 20 frame split 80119
    (Carrier.stop 189 schedule gridRef14x106) = true := by decide +kernel

theorem entered : Lift.Entry rule 80119 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,48,35⟩ 188 20 80119
    (Carrier.stop 189 schedule gridRef14x106) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80119 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80119 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 185 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 89, 94, 96, 98, 99, 109, 110, 111, 112, 122, 123, 127, 128, 129, 134, 137, 138, 140, 141, 143, 146, 150, 152, 153, 155, 158, 160, 162, 163, 164, 165, 166, 168, 169, 171, 174, 177, 178, 182, 183, 184, 185]

theorem transferred : RawEntry witness split 80119 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80119 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80119 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=80119) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80119+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=80119) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 80119 frame ∧
      Highway (fun i => orbit v (80119+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x106
