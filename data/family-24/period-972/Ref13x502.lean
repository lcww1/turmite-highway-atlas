import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x502 196 0xc00d00000100000000000100200300400500600700800000100000100200000000100200300000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300000000000100200300000000100200000000100200000000100200000100200000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 28 "" 16384 4940
#last_grid gridRef13x502 runRef13x502

namespace Ref13x502
def rule := Lift.literal 195 [11, 24, 37, 50, 63, 76, 79, 80, 83, 86, 87, 90, 91, 94, 95, 99, 100, 101, 105, 117, 130, 143, 156, 170, 174, 175, 178, 180, 189, 190, 191, 193]
def split : Second.Split 11 := ⟨4,8,1,4,1,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,2),.south⟩
def schedule := 0xc00d00000100000000000100200300400500600700800000100000100200000000100200300000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300000000000100200300000000100200000000100200000000100200000100200000000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 196 schedule :=
  Lift.checked (k:=195) (rs:=[11, 24, 37, 50, 63, 76, 79, 80, 83, 86, 87, 90, 91, 94, 95, 99, 100, 101, 105, 117, 130, 143, 156, 170, 174, 175, 178, 180, 189, 190, 191, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=195) (rs:=[11, 24, 37, 50, 63, 76, 79, 80, 83, 86, 87, 90, 91, 94, 95, 99, 100, 101, 105, 117, 130, 143, 156, 170, 174, 175, 178, 180, 189, 190, 191, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 196 schedule 4940 (start 28) gridRef13x502 := runRef13x502

theorem grid : Lift.gate 196 26 28 frame split 45725
    (Carrier.stop 196 schedule gridRef13x502) = true := by decide +kernel

theorem entered : Lift.Entry rule 45725 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-12,34,38⟩ 195 28 45725
    (Carrier.stop 196 schedule gridRef13x502) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45725 ≤ 195 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45725 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [11, 24, 37, 50, 63, 76, 79, 80, 83, 86, 87, 90, 91, 94, 95, 99, 100, 101, 105, 117, 130, 143, 156, 170, 174, 175, 178, 180, 189, 190, 191, 193]

theorem transferred : RawEntry witness split 45725 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45725 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45725 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=45725) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45725+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=45725) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 195 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45725 frame ∧
      Highway (fun i => orbit v (45725+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=195) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x502
