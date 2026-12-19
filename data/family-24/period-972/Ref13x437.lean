import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x437 190 0xc00000000100200300400000100200000100200300000100000000000000100200300000100200300400500000100200300000000100000000000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 18 "" 16384 7020
#last_grid gridRef13x437 runRef13x437

namespace Ref13x437
def rule := Lift.literal 189 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 152, 153, 155, 156, 160, 166, 170, 171, 172, 173, 175, 179, 182, 187, 188]
def split : Second.Split 11 := ⟨5,3,6,3,6,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00000000100200300400000100200000100200300000100000000000000100200300000100200300400500000100200300000000100000000000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 152, 153, 155, 156, 160, 166, 170, 171, 172, 173, 175, 179, 182, 187, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=189) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 152, 153, 155, 156, 160, 166, 170, 171, 172, 173, 175, 179, 182, 187, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 7020 (start 18) gridRef13x437 := runRef13x437

theorem grid : Lift.gate 190 15 18 frame split 47017
    (Carrier.stop 190 schedule gridRef13x437) = true := by decide +kernel

theorem entered : Lift.Entry rule 47017 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-21,35,36⟩ 189 18 47017
    (Carrier.stop 190 schedule gridRef13x437) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47017 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47017 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 152, 153, 155, 156, 160, 166, 170, 171, 172, 173, 175, 179, 182, 187, 188]

theorem transferred : RawEntry witness split 47017 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47017 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47017 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=47017) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47017+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=47017) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47017 frame ∧
      Highway (fun i => orbit v (47017+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x437
