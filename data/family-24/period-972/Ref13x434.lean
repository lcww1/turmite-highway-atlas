import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x434 237 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00c00000100000000000100000000100000100000000100200000000000100200000000100000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000100000000100000100000000100200000000000100200000000100000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 23 "" 16384 11630
#last_grid gridRef13x434 runRef13x434

namespace Ref13x434
def rule := Lift.literal 236 [11, 24, 37, 50, 63, 75, 76, 77, 81, 83, 84, 87, 88, 89, 92, 93, 95, 97, 98, 100, 101, 102, 104, 117, 130, 143, 156, 169, 181, 182, 183, 187, 189, 190, 193, 194, 195, 198, 199, 201, 203, 204, 206, 207, 208, 210, 223]
def split : Second.Split 11 := ⟨3,6,2,5,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,-25),.east⟩
def schedule := 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00c00000100000000000100000000100000100000000100200000000000100200000000100000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000000000100000000100000100000000100200000000000100200000000100000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 83, 84, 87, 88, 89, 92, 93, 95, 97, 98, 100, 101, 102, 104, 117, 130, 143, 156, 169, 181, 182, 183, 187, 189, 190, 193, 194, 195, 198, 199, 201, 203, 204, 206, 207, 208, 210, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=236) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 83, 84, 87, 88, 89, 92, 93, 95, 97, 98, 100, 101, 102, 104, 117, 130, 143, 156, 169, 181, 182, 183, 187, 189, 190, 193, 194, 195, 198, 199, 201, 203, 204, 206, 207, 208, 210, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 11630 (start 23) gridRef13x434 := runRef13x434

theorem grid : Lift.gate 237 17 23 frame split 93798
    (Carrier.stop 237 schedule gridRef13x434) = true := by decide +kernel

theorem entered : Lift.Entry rule 93798 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-30,44,51⟩ 236 23 93798
    (Carrier.stop 237 schedule gridRef13x434) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93798 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93798 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 76, 77, 81, 83, 84, 87, 88, 89, 92, 93, 95, 97, 98, 100, 101, 102, 104]

theorem transferred : RawEntry witness split 93798 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93798 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93798 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=93798) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93798+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=93798) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93798 frame ∧
      Highway (fun i => orbit v (93798+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x434
