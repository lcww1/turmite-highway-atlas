import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x327 200 0xc00d00000100200000100200000000000100200000100000100200000000000100000100200300000100200300000000100000000100000100000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 7122
#last_grid gridRef13x327 runRef13x327

namespace Ref13x327
def rule := Lift.literal 199 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 163, 165, 166, 168, 169, 173, 177, 179, 180, 181, 184, 186, 189, 190, 191, 194, 197]
def split : Second.Split 11 := ⟨2,7,3,6,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00d00000100200000100200000000000100200000100000100200000000000100000100200300000100200300000000100000000100000100000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 163, 165, 166, 168, 169, 173, 177, 179, 180, 181, 184, 186, 189, 190, 191, 194, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=199) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 163, 165, 166, 168, 169, 173, 177, 179, 180, 181, 184, 186, 189, 190, 191, 194, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 7122 (start 23) gridRef13x327 := runRef13x327

theorem grid : Lift.gate 200 15 23 frame split 62958
    (Carrier.stop 200 schedule gridRef13x327) = true := by decide +kernel

theorem entered : Lift.Entry rule 62958 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-26,38,44⟩ 199 23 62958
    (Carrier.stop 200 schedule gridRef13x327) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62958 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62958 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 197 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 161, 163, 165, 166, 168, 169, 173, 177, 179, 180, 181, 184, 186, 189, 190, 191, 194, 197]

theorem transferred : RawEntry witness split 62958 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62958 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62958 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=62958) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62958+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=62958) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62958 frame ∧
      Highway (fun i => orbit v (62958+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x327
