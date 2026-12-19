import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x240 243 0xf00000100200300400500000100200300000000100200000100200300000000100200300400500000100000100200300400000100000100200300000100000000100200300000000100200300000100000100200300000000000000000000000100200300000000000100200000000100000000100200000000100200000100200300000000000100000000100200000000000000000100000000100200300400000100000000100000000100200000000000100200300000100200300000000000000000000000000100200000000000100200300400000000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 19035
#last_grid gridRef16x240 runRef16x240

namespace Ref16x240
def rule := Lift.literal 242 [14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 120, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 143, 144, 145, 146, 147, 150, 151, 153, 154, 155, 159, 162, 163, 166, 167, 169, 170, 173, 174, 175, 179, 180, 181, 182, 183, 184, 185, 189, 191, 195, 196, 200, 201, 203, 207, 209, 214, 216, 222, 223, 227, 230, 231, 235, 241]
def split : Second.Split 14 := ⟨1,3,0,10,9,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,31),.west⟩
def schedule := 0xf00000100200300400500000100200300000000100200000100200300000000100200300400500000100000100200300400000100000100200300000100000000100200300000000100200300000100000100200300000000000000000000000100200300000000000100200000000100000000100200000000100200000100200300000000000100000000100200000000000000000100000000100200300400000100000000100000000100200000000000100200300000100200300000000000000000000000000100200000000000100200300400000000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 120, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 143, 144, 145, 146, 147, 150, 151, 153, 154, 155, 159, 162, 163, 166, 167, 169, 170, 173, 174, 175, 179, 180, 181, 182, 183, 184, 185, 189, 191, 195, 196, 200, 201, 203, 207, 209, 214, 216, 222, 223, 227, 230, 231, 235, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=242) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 120, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 143, 144, 145, 146, 147, 150, 151, 153, 154, 155, 159, 162, 163, 166, 167, 169, 170, 173, 174, 175, 179, 180, 181, 182, 183, 184, 185, 189, 191, 195, 196, 200, 201, 203, 207, 209, 214, 216, 222, 223, 227, 230, 231, 235, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 19035 (start 24) gridRef16x240 := runRef16x240

theorem grid : Lift.gate 243 15 24 frame split 118922
    (Carrier.stop 243 schedule gridRef16x240) = true := by decide +kernel

theorem entered : Lift.Entry rule 118922 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-11,49,46⟩ 242 24 118922
    (Carrier.stop 243 schedule gridRef16x240) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 118922 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 118922 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [14, 30, 46, 62, 78, 94, 95, 96, 97, 98, 99, 104, 105, 106, 109, 110, 111, 112, 113, 114, 115, 116, 120, 124, 125, 126, 129, 130, 132, 133, 135, 140, 141, 143, 144, 145, 146, 147, 150, 151, 153, 154, 155, 159, 162, 163, 166, 167, 169, 170, 173, 174, 175, 179, 180, 181, 182, 183, 184, 185, 189, 191, 195, 196, 200, 201, 203, 207, 209, 214, 216, 222, 223, 227, 230, 231, 235, 241]

theorem transferred : RawEntry witness split 118922 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 118922 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 118922 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=118922) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (118922+i)) 1212 (-2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=118922) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 118922 frame ∧
      Highway (fun i => orbit v (118922+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x240
