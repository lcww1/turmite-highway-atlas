import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x409 202 0xc00d00e00000000100200300400500000000100000100000100000000100000100200300000100200000100000100200000100200000000100200300000100000100000100000100000100000100000100000000100200000100000000000100200000000000000000100200300400000000000000000100200300400500600700800900000100200300400500600700800000100200300400000100200300400000000100000100000100000100000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 3665
#last_grid gridRef13x409 runRef13x409

namespace Ref13x409
def rule := Lift.literal 201 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 113, 123, 124, 125, 126, 127, 132, 133, 134, 135, 136, 139, 140, 141, 143, 146, 147, 149, 151, 153, 155, 157, 159, 161, 165, 166, 169, 172, 174, 177, 181, 183, 184, 186, 188, 190, 191, 197, 198]
def split : Second.Split 11 := ⟨5,5,10,3,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0xc00d00e00000000100200300400500000000100000100000100000000100000100200300000100200000100000100200000100200000000100200300000100000100000100000100000100000100000100000000100200000100000000000100200000000000000000100200300400000000000000000100200300400500600700800900000100200300400500600700800000100200300400000100200300400000000100000100000100000100000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 202 schedule :=
  Lift.checked (k:=201) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 113, 123, 124, 125, 126, 127, 132, 133, 134, 135, 136, 139, 140, 141, 143, 146, 147, 149, 151, 153, 155, 157, 159, 161, 165, 166, 169, 172, 174, 177, 181, 183, 184, 186, 188, 190, 191, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=201) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 113, 123, 124, 125, 126, 127, 132, 133, 134, 135, 136, 139, 140, 141, 143, 146, 147, 149, 151, 153, 155, 157, 159, 161, 165, 166, 169, 172, 174, 177, 181, 183, 184, 186, 188, 190, 191, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 202 schedule 3665 (start 17) gridRef13x409 := runRef13x409

theorem grid : Lift.gate 202 19 17 frame split 33760
    (Carrier.stop 202 schedule gridRef13x409) = true := by decide +kernel

theorem entered : Lift.Entry rule 33760 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,35,29⟩ 201 17 33760
    (Carrier.stop 202 schedule gridRef13x409) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 33760 ≤ 201 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 33760 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 113, 123, 124, 125, 126, 127, 132, 133, 134, 135, 136, 139, 140, 141, 143, 146, 147, 149, 151, 153, 155, 157, 159, 161, 165, 166, 169, 172, 174, 177, 181, 183, 184, 186, 188, 190, 191, 197, 198]

theorem transferred : RawEntry witness split 33760 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 33760 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 33760 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33760) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (33760+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=33760) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 201 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 33760 frame ∧
      Highway (fun i => orbit v (33760+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=201) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x409
