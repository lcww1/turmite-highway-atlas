import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x237 215 0xd00e00000100000000100000100000000000000000100200300000000100200300400500600000100200300400500000100000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 7643
#last_grid gridRef14x237 runRef14x237

namespace Ref14x237
def rule := Lift.literal 214 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 189, 196, 197, 201, 202, 203, 204, 205, 207, 209, 210, 212]
def split : Second.Split 12 := ⟨8,3,9,1,7,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xd00e00000100000000100000100000000000000000100200300000000100200300400500600000100200300400500000100000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 189, 196, 197, 201, 202, 203, 204, 205, 207, 209, 210, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=214) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 189, 196, 197, 201, 202, 203, 204, 205, 207, 209, 210, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 7643 (start 19) gridRef14x237 := runRef14x237

theorem grid : Lift.gate 215 22 19 frame split 73378
    (Carrier.stop 215 schedule gridRef14x237) = true := by decide +kernel

theorem entered : Lift.Entry rule 73378 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-25,41,49⟩ 214 19 73378
    (Carrier.stop 215 schedule gridRef14x237) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73378 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73378 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 189, 196, 197, 201, 202, 203, 204, 205, 207, 209, 210, 212]

theorem transferred : RawEntry witness split 73378 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73378 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73378 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=73378) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73378+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=73378) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73378 frame ∧
      Highway (fun i => orbit v (73378+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x237
