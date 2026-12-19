import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x421 217 0xd00000000100200300000000100000100200300000100000100000100200300000000000000000100000000100000000000000000000000100200300000000000100200000100200000100200000100200300000000100000000000100200300000100200000100000100200300000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 16 "" 16384 5481
#last_grid gridRef14x421 runRef14x421

namespace Ref14x421
def rule := Lift.literal 216 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 174, 175, 176, 180, 181, 182, 183, 184, 185, 186, 188, 189, 191, 192, 193, 194, 195, 199, 201, 203, 207, 209, 210, 214, 215]
def split : Second.Split 12 := ⟨7,0,7,2,10,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xd00000000100200300000000100000100200300000100000100000100200300000000000000000100000000100000000000000000000000100200300000000000100200000100200000100200000100200300000000100000000000100200300000100200000100000100200300000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 174, 175, 176, 180, 181, 182, 183, 184, 185, 186, 188, 189, 191, 192, 193, 194, 195, 199, 201, 203, 207, 209, 210, 214, 215]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=216) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 174, 175, 176, 180, 181, 182, 183, 184, 185, 186, 188, 189, 191, 192, 193, 194, 195, 199, 201, 203, 207, 209, 210, 214, 215]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 5481 (start 16) gridRef14x421 := runRef14x421

theorem grid : Lift.gate 217 13 16 frame split 40959
    (Carrier.stop 217 schedule gridRef14x421) = true := by decide +kernel

theorem entered : Lift.Entry rule 40959 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,36,31⟩ 216 16 40959
    (Carrier.stop 217 schedule gridRef14x421) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 40959 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 40959 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 215 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 147, 149, 152, 156, 157, 158, 160, 161, 165, 168, 171, 174, 175, 176, 180, 181, 182, 183, 184, 185, 186, 188, 189, 191, 192, 193, 194, 195, 199, 201, 203, 207, 209, 210, 214, 215]

theorem transferred : RawEntry witness split 40959 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 40959 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 40959 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=40959) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (40959+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=40959) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 40959 frame ∧
      Highway (fun i => orbit v (40959+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x421
