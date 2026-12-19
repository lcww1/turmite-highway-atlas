import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x460 252 0xc00000000100200300000100000100000000100000000100000100200000100000100200000000100000000000000100000100000000000000000000100000100000000000000000000100200300000000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 33 "" 16384 20098
#last_grid gridRef13x460 runRef13x460

namespace Ref13x460
def rule := Lift.literal 251 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 199, 203, 204, 205, 206, 207, 208, 210, 212, 213, 214, 215, 216, 217, 219, 221, 222, 223, 224, 226, 227, 230, 232, 235, 237, 238, 240, 241, 243, 245, 249, 250]
def split : Second.Split 11 := ⟨3,8,4,5,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-28),.south⟩
def schedule := 0xc00000000100200300000100000100000000100000000100000100200000100000100200000000100000000000000100000100000000000000000000100000100000000000000000000100200300000000000100200300000100200000100000000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200000000100200300000000000100000000000000100200300400000000000100200000000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 252 schedule :=
  Lift.checked (k:=251) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 199, 203, 204, 205, 206, 207, 208, 210, 212, 213, 214, 215, 216, 217, 219, 221, 222, 223, 224, 226, 227, 230, 232, 235, 237, 238, 240, 241, 243, 245, 249, 250]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=251) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 199, 203, 204, 205, 206, 207, 208, 210, 212, 213, 214, 215, 216, 217, 219, 221, 222, 223, 224, 226, 227, 230, 232, 235, 237, 238, 240, 241, 243, 245, 249, 250]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 252 schedule 20098 (start 33) gridRef13x460 := runRef13x460

theorem grid : Lift.gate 252 15 33 frame split 140133
    (Carrier.stop 252 schedule gridRef13x460) = true := by decide +kernel

theorem entered : Lift.Entry rule 140133 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-31,59,54⟩ 251 33 140133
    (Carrier.stop 252 schedule gridRef13x460) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 140133 ≤ 251 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 140133 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 250 [11, 24, 37, 50, 63, 75, 76, 78, 79, 80, 83, 84, 85, 90, 91, 92, 93, 95, 96, 97, 101, 102, 105, 117, 130, 143, 156, 169, 181, 182, 183, 186, 187, 188, 190, 193, 197, 198, 199, 203, 204, 205, 206, 207, 208, 210, 212, 213, 214, 215, 216, 217, 219, 221, 222, 223, 224, 226, 227, 230, 232, 235, 237, 238, 240, 241, 243, 245, 249, 250]

theorem transferred : RawEntry witness split 140133 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 140133 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 140133 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=140133) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (140133+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=140133) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 251 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 140133 frame ∧
      Highway (fun i => orbit v (140133+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=251) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x460
