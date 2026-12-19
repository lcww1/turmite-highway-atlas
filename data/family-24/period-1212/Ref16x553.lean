import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x553 230 0xf01001101201301401501600000100000100200000000000000100000000000100000100000100000100200300000100200000100200300000000000100000100200000000000000000100200300400500000000100200300400500600000100200000000100200000100000000100000100000100000000100000100200000000000100000100200300400000000100000100000000000100000100200000100000000000100000000100200300000000000000100000000100200000100200300400000000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 13 "" 16384 7382
#last_grid gridRef16x553 runRef16x553

namespace Ref16x553
def rule := Lift.literal 229 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 151, 153, 155, 157, 158, 160, 163, 164, 167, 174, 175, 181, 182, 183, 184, 185, 188, 190, 191, 192, 196, 199, 203, 205, 207, 209, 210, 211, 213, 214, 215, 216, 219, 221]
def split : Second.Split 14 := ⟨9,2,1,2,10,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-22),.south⟩
def schedule := 0xf01001101201301401501600000100000100200000000000000100000000000100000100000100000100200300000100200000100200300000000000100000100200000000000000000100200300400500000000100200300400500600000100200000000100200000100000000100000100000100000000100000100200000000000100000100200300400000000100000100000000000100000100200000100000000000100000000100200300000000000000100000000100200000100200300400000000000000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 151, 153, 155, 157, 158, 160, 163, 164, 167, 174, 175, 181, 182, 183, 184, 185, 188, 190, 191, 192, 196, 199, 203, 205, 207, 209, 210, 211, 213, 214, 215, 216, 219, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=229) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 151, 153, 155, 157, 158, 160, 163, 164, 167, 174, 175, 181, 182, 183, 184, 185, 188, 190, 191, 192, 196, 199, 203, 205, 207, 209, 210, 211, 213, 214, 215, 216, 219, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 7382 (start 13) gridRef16x553 := runRef16x553

theorem grid : Lift.gate 230 13 13 frame split 55329
    (Carrier.stop 230 schedule gridRef16x553) = true := by decide +kernel

theorem entered : Lift.Entry rule 55329 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-23,31,39⟩ 229 13 55329
    (Carrier.stop 230 schedule gridRef16x553) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55329 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55329 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [14, 30, 46, 62, 78, 93, 94, 95, 96, 97, 98, 99, 104, 107, 108, 110, 111, 112, 113, 117, 118, 120, 121, 122, 124, 127, 129, 130, 131, 133, 135, 136, 141, 143, 144, 145, 148, 150, 151, 153, 155, 157, 158, 160, 163, 164, 167, 174, 175, 181, 182, 183, 184, 185, 188, 190, 191, 192, 196, 199, 203, 205, 207, 209, 210, 211, 213, 214, 215, 216, 219, 221]

theorem transferred : RawEntry witness split 55329 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55329 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55329 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=55329) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55329+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=55329) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55329 frame ∧
      Highway (fun i => orbit v (55329+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x553
