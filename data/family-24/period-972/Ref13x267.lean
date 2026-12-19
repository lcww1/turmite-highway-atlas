import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x267 216 0xc00000000000100000000100200300400000100000100200300400000100000100200000000000000100200300400000100200000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 30 "" 16384 12319
#last_grid gridRef13x267 runRef13x267

namespace Ref13x267
def rule := Lift.literal 215 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 189, 190, 191, 192, 195, 197, 202, 204, 209, 210, 212, 213, 214]
def split : Second.Split 11 := ⟨6,7,8,2,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(12,-26),.east⟩
def schedule := 0xc00000000000100000000100200300400000100000100200300400000100000100200000000000000100200300400000100200000000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 189, 190, 191, 192, 195, 197, 202, 204, 209, 210, 212, 213, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=215) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 189, 190, 191, 192, 195, 197, 202, 204, 209, 210, 212, 213, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 12319 (start 30) gridRef13x267 := runRef13x267

theorem grid : Lift.gate 216 15 30 frame split 100268
    (Carrier.stop 216 schedule gridRef13x267) = true := by decide +kernel

theorem entered : Lift.Entry rule 100268 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-29,46,53⟩ 215 30 100268
    (Carrier.stop 216 schedule gridRef13x267) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 100268 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 100268 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 181, 184, 189, 190, 191, 192, 195, 197, 202, 204, 209, 210, 212, 213, 214]

theorem transferred : RawEntry witness split 100268 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 100268 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 100268 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=100268) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (100268+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=100268) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 100268 frame ∧
      Highway (fun i => orbit v (100268+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x267
