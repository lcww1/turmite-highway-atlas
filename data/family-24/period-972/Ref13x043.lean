import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x043 268 0xc00000100200000100200300000100200300000000000000000100200000000100200000100200000000100000100200000000000000100000000000000100200000100000100000100000100200300400500600700000100200000000100200300400000100200000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 33 "" 16384 21157
#last_grid gridRef13x043 runRef13x043

namespace Ref13x043
def rule := Lift.literal 267 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 218, 220, 222, 224, 227, 228, 229, 230, 232, 233, 234, 235, 238, 240, 241, 244, 247, 248, 251, 252, 253, 254, 255, 259, 263, 266]
def split : Second.Split 11 := ⟨0,3,7,8,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-29),.south⟩
def schedule := 0xc00000100200000100200300000100200300000000000000000100200000000100200000100200000000100000100200000000000000100000000000000100200000100000100000100000100200300400500600700000100200000000100200300400000100200000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 268 schedule :=
  Lift.checked (k:=267) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 218, 220, 222, 224, 227, 228, 229, 230, 232, 233, 234, 235, 238, 240, 241, 244, 247, 248, 251, 252, 253, 254, 255, 259, 263, 266]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=267) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 218, 220, 222, 224, 227, 228, 229, 230, 232, 233, 234, 235, 238, 240, 241, 244, 247, 248, 251, 252, 253, 254, 255, 259, 263, 266]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 268 schedule 21157 (start 33) gridRef13x043 := runRef13x043

theorem grid : Lift.gate 268 14 33 frame split 150667
    (Carrier.stop 268 schedule gridRef13x043) = true := by decide +kernel

theorem entered : Lift.Entry rule 150667 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-31,61,55⟩ 267 33 150667
    (Carrier.stop 268 schedule gridRef13x043) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 150667 ≤ 267 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 150667 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 266 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 201, 206, 207, 210, 218, 220, 222, 224, 227, 228, 229, 230, 232, 233, 234, 235, 238, 240, 241, 244, 247, 248, 251, 252, 253, 254, 255, 259, 263, 266]

theorem transferred : RawEntry witness split 150667 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 150667 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 150667 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=150667) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (150667+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=150667) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 267 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 150667 frame ∧
      Highway (fun i => orbit v (150667+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=267) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x043
