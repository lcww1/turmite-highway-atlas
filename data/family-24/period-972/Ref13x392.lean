import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x392 238 0xc00d00e00000100000000000000100200300400000100000100000100200300400000000100000100200300400000000000000000100200300000100200000100000100200300400000100000100000100200000100000100200000000000100000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 32 "" 16384 11444
#last_grid gridRef13x392 runRef13x392

namespace Ref13x392
def rule := Lift.literal 237 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 173, 175, 176, 177, 180, 182, 185, 187, 189, 194, 196, 199, 203, 204, 205, 206, 207, 212, 214, 215, 220, 222, 224, 229, 230, 231, 232, 234]
def split : Second.Split 11 := ⟨5,7,3,3,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-15),.east⟩
def schedule := 0xc00d00e00000100000000000000100200300400000100000100000100200300400000000100000100200300400000000000000000100200300000100200000100000100200300400000100000100000100200000100000100200000000000100000100200300400000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 238 schedule :=
  Lift.checked (k:=237) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 173, 175, 176, 177, 180, 182, 185, 187, 189, 194, 196, 199, 203, 204, 205, 206, 207, 212, 214, 215, 220, 222, 224, 229, 230, 231, 232, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=237) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 173, 175, 176, 177, 180, 182, 185, 187, 189, 194, 196, 199, 203, 204, 205, 206, 207, 212, 214, 215, 220, 222, 224, 229, 230, 231, 232, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 238 schedule 11444 (start 32) gridRef13x392 := runRef13x392

theorem grid : Lift.gate 238 21 32 frame split 100878
    (Carrier.stop 238 schedule gridRef13x392) = true := by decide +kernel

theorem entered : Lift.Entry rule 100878 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-28,-24,49,50⟩ 237 32 100878
    (Carrier.stop 238 schedule gridRef13x392) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100878 ≤ 237 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100878 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 173, 175, 176, 177, 180, 182, 185, 187, 189, 194, 196, 199, 203, 204, 205, 206, 207, 212, 214, 215, 220, 222, 224, 229, 230, 231, 232, 234]

theorem transferred : RawEntry witness split 100878 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100878 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100878 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=100878) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100878+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=100878) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 237 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100878 frame ∧
      Highway (fun i => orbit v (100878+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=237) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x392
