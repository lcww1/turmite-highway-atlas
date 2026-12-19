import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x411 225 0xc00d00000100000100000100000100200000100000100000100200300000000000000000000100000100000100000000100000000000000100000000000100000100000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 10302
#last_grid gridRef13x411 runRef13x411

namespace Ref13x411
def rule := Lift.literal 224 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 182, 184, 185, 186, 188, 189, 190, 191, 193, 194, 196, 198, 200, 201, 202, 203, 204, 205, 209, 211, 213, 216, 218, 220, 222]
def split : Second.Split 11 := ⟨3,4,3,5,5,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00d00000100000100000100000100200000100000100000100200300000000000000000000100000100000100000000100000000000000100000000000100000100000000000100200000000000100000000000000100200300000100200000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 182, 184, 185, 186, 188, 189, 190, 191, 193, 194, 196, 198, 200, 201, 202, 203, 204, 205, 209, 211, 213, 216, 218, 220, 222]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=224) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 182, 184, 185, 186, 188, 189, 190, 191, 193, 194, 196, 198, 200, 201, 202, 203, 204, 205, 209, 211, 213, 216, 218, 220, 222]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 10302 (start 23) gridRef13x411 := runRef13x411

theorem grid : Lift.gate 225 17 23 frame split 78522
    (Carrier.stop 225 schedule gridRef13x411) = true := by decide +kernel

theorem entered : Lift.Entry rule 78522 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-28,37,50⟩ 224 23 78522
    (Carrier.stop 225 schedule gridRef13x411) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 78522 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 78522 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 222 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 164, 168, 169, 170, 171, 173, 174, 175, 178, 179, 180, 182, 184, 185, 186, 188, 189, 190, 191, 193, 194, 196, 198, 200, 201, 202, 203, 204, 205, 209, 211, 213, 216, 218, 220, 222]

theorem transferred : RawEntry witness split 78522 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 78522 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 78522 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=78522) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (78522+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=78522) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 78522 frame ∧
      Highway (fun i => orbit v (78522+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x411
