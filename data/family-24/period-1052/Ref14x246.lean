import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x246 213 0xd00000000100000000100000100200000100200300400000000100200300400000000100000100000100200300000100200300400000000100000000000100200000000100200300400500600700800900a00b00c00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f01001100000000100000100200300400500600700800000100000100000100200300400500000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 31 "" 16384 10523
#last_grid gridRef14x246 runRef14x246

namespace Ref14x246
def rule := Lift.literal 212 [12, 26, 40, 54, 68, 82, 83, 89, 91, 93, 102, 104, 105, 123, 136, 149, 168, 169, 172, 173, 174, 176, 177, 182, 186, 188, 190, 191, 196, 197, 202, 205, 207, 208, 210, 211]
def split : Second.Split 12 := ⟨8,3,0,1,7,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-30),.east⟩
def schedule := 0xd00000000100000000100000100200000100200300400000000100200300400000000100000100000100200300000100200300400000000100000000000100200000000100200300400500600700800900a00b00c00d00e00f01001101200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00e00f01001100000000100000100200300400500600700800000100000100000100200300400500000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[12, 26, 40, 54, 68, 82, 83, 89, 91, 93, 102, 104, 105, 123, 136, 149, 168, 169, 172, 173, 174, 176, 177, 182, 186, 188, 190, 191, 196, 197, 202, 205, 207, 208, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=212) (rs:=[12, 26, 40, 54, 68, 82, 83, 89, 91, 93, 102, 104, 105, 123, 136, 149, 168, 169, 172, 173, 174, 176, 177, 182, 186, 188, 190, 191, 196, 197, 202, 205, 207, 208, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 10523 (start 31) gridRef14x246 := runRef14x246

theorem grid : Lift.gate 213 15 31 frame split 128076
    (Carrier.stop 213 schedule gridRef14x246) = true := by decide +kernel

theorem entered : Lift.Entry rule 128076 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-27,-33,55,66⟩ 212 31 128076
    (Carrier.stop 213 schedule gridRef14x246) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 128076 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 128076 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [12, 26, 40, 54, 68, 82, 83, 89, 91, 93, 102, 104, 105, 123, 136, 149, 168, 169, 172, 173, 174, 176, 177, 182, 186, 188, 190, 191, 196, 197, 202, 205, 207, 208, 210, 211]

theorem transferred : RawEntry witness split 128076 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 128076 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 128076 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=128076) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (128076+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=128076) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 128076 frame ∧
      Highway (fun i => orbit v (128076+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x246
