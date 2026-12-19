import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x308 216 0xc00d00000100200300000000000100000100200300000100000100200300000000100200000100000100200000000100200000000100200300400500600700800000000000000000100000000100000100200000000000000100200300400500000000000100000100000100200000000100200000100200300000100000100000000100200300000100200300400500000100200000000100200000000000000000100200300400000100000100000000100200000100200000000100200300400500600000100200300000100200000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 6837
#last_grid gridRef13x308 runRef13x308

namespace Ref13x308
def rule := Lift.literal 215 [11, 24, 37, 50, 63, 75, 77, 80, 84, 91, 92, 95, 98, 99, 101, 103, 108, 109, 110, 111, 112, 115, 116, 119, 125, 129, 130, 132, 134, 138, 141, 142, 145, 147, 149, 150, 151, 157, 158, 159, 160, 163, 165, 166, 168, 169, 170, 171, 172, 181, 182, 185, 186, 189, 191, 194, 195, 199, 201, 205, 207, 208, 209, 213]
def split : Second.Split 11 := ⟨6,4,3,2,5,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,17),.west⟩
def schedule := 0xc00d00000100200300000000000100000100200300000100000100200300000000100200000100000100200000000100200000000100200300400500600700800000000000000000100000000100000100200000000000000100200300400500000000000100000100000100200000000100200000100200300000100000100000000100200300000100200300400500000100200000000100200000000000000000100200300400000100000100000000100200000100200000000100200300400500600000100200300000100200000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[11, 24, 37, 50, 63, 75, 77, 80, 84, 91, 92, 95, 98, 99, 101, 103, 108, 109, 110, 111, 112, 115, 116, 119, 125, 129, 130, 132, 134, 138, 141, 142, 145, 147, 149, 150, 151, 157, 158, 159, 160, 163, 165, 166, 168, 169, 170, 171, 172, 181, 182, 185, 186, 189, 191, 194, 195, 199, 201, 205, 207, 208, 209, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=215) (rs:=[11, 24, 37, 50, 63, 75, 77, 80, 84, 91, 92, 95, 98, 99, 101, 103, 108, 109, 110, 111, 112, 115, 116, 119, 125, 129, 130, 132, 134, 138, 141, 142, 145, 147, 149, 150, 151, 157, 158, 159, 160, 163, 165, 166, 168, 169, 170, 171, 172, 181, 182, 185, 186, 189, 191, 194, 195, 199, 201, 205, 207, 208, 209, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 6837 (start 19) gridRef13x308 := runRef13x308

theorem grid : Lift.gate 216 17 19 frame split 55902
    (Carrier.stop 216 schedule gridRef13x308) = true := by decide +kernel

theorem entered : Lift.Entry rule 55902 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,36,41⟩ 215 19 55902
    (Carrier.stop 216 schedule gridRef13x308) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55902 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55902 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [11, 24, 37, 50, 63, 75, 77, 80, 84, 91, 92, 95, 98, 99, 101, 103, 108, 109, 110, 111, 112, 115, 116, 119, 125, 129, 130, 132, 134, 138, 141, 142, 145, 147, 149, 150, 151, 157, 158, 159, 160, 163, 165, 166, 168, 169, 170, 171, 172, 181, 182, 185, 186, 189, 191, 194, 195, 199, 201, 205, 207, 208, 209, 213]

theorem transferred : RawEntry witness split 55902 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55902 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55902 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=55902) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55902+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=55902) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55902 frame ∧
      Highway (fun i => orbit v (55902+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x308
