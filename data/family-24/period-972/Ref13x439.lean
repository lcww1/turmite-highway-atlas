import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x439 252 0xc00000100000000000100200300400000100200300400500600000000000100200300000000000000100200000000100200300400000000100200300400500000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 25 "" 16384 13895
#last_grid gridRef13x439 runRef13x439

namespace Ref13x439
def rule := Lift.literal 251 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 221, 222, 225, 226, 227, 228, 232, 233, 234, 241, 246, 247, 248, 250]
def split : Second.Split 11 := ⟨3,6,7,5,3,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,21),.west⟩
def schedule := 0xc00000100000000000100200300400000100200300400500600000000000100200300000000000000100200000000100200300400000000100200300400500000100200000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 252 schedule :=
  Lift.checked (k:=251) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 221, 222, 225, 226, 227, 228, 232, 233, 234, 241, 246, 247, 248, 250]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=251) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 221, 222, 225, 226, 227, 228, 232, 233, 234, 241, 246, 247, 248, 250]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 252 schedule 13895 (start 25) gridRef13x439 := runRef13x439

theorem grid : Lift.gate 252 15 25 frame split 106838
    (Carrier.stop 252 schedule gridRef13x439) = true := by decide +kernel

theorem entered : Lift.Entry rule 106838 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-21,50,46⟩ 251 25 106838
    (Carrier.stop 252 schedule gridRef13x439) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 106838 ≤ 251 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 106838 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 250 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 209, 215, 216, 221, 222, 225, 226, 227, 228, 232, 233, 234, 241, 246, 247, 248, 250]

theorem transferred : RawEntry witness split 106838 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 106838 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 106838 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=106838) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (106838+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=106838) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 251 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 106838 frame ∧
      Highway (fun i => orbit v (106838+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=251) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x439
