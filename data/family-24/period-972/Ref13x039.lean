import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x039 235 0xc00d00000100200000000100200000000100000000000100200000000100000100000000000100000000100000100200300000000100000000100200000100200000000100200300400500600700000000000100000000000100200000100200000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 24 "" 16384 7633
#last_grid gridRef13x039 runRef13x039

namespace Ref13x039
def rule := Lift.literal 234 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 173, 176, 177, 178, 180, 181, 182, 190, 191, 194, 197, 198, 200, 201, 205, 207, 208, 210, 211, 212, 214, 216, 217, 220, 221, 222, 224, 225, 228, 229, 232]
def split : Second.Split 11 := ⟨8,6,8,0,3,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xc00d00000100200000000100200000000100000000000100200000000100000100000000000100000000100000100200300000000100000000100200000100200000000100200300400500600700000000000100000000000100200000100200000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 173, 176, 177, 178, 180, 181, 182, 190, 191, 194, 197, 198, 200, 201, 205, 207, 208, 210, 211, 212, 214, 216, 217, 220, 221, 222, 224, 225, 228, 229, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=234) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 173, 176, 177, 178, 180, 181, 182, 190, 191, 194, 197, 198, 200, 201, 205, 207, 208, 210, 211, 212, 214, 216, 217, 220, 221, 222, 224, 225, 228, 229, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 7633 (start 24) gridRef13x039 := runRef13x039

theorem grid : Lift.gate 235 15 24 frame split 71068
    (Carrier.stop 235 schedule gridRef13x039) = true := by decide +kernel

theorem entered : Lift.Entry rule 71068 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-19,40,45⟩ 234 24 71068
    (Carrier.stop 235 schedule gridRef13x039) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 71068 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 71068 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 170, 173, 176, 177, 178, 180, 181, 182, 190, 191, 194, 197, 198, 200, 201, 205, 207, 208, 210, 211, 212, 214, 216, 217, 220, 221, 222, 224, 225, 228, 229, 232]

theorem transferred : RawEntry witness split 71068 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 71068 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 71068 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=71068) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (71068+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=71068) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 71068 frame ∧
      Highway (fun i => orbit v (71068+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x039
