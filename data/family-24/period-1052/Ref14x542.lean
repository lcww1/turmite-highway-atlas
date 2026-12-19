import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x542 233 0xd00e00f01001100000000100200000000100200300400500600700800000000100200300000000000000100200300000100000100000100200000100200000000000100000000000100000100000000000100000100000000000000100200000000100000000000100000000000000100000100200000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 18 "" 16384 10702
#last_grid gridRef14x542 runRef14x542

namespace Ref14x542
def rule := Lift.literal 232 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 186, 187, 189, 190, 191, 194, 197, 199, 201, 205, 206, 207, 208, 212, 213, 222, 223, 226, 227]
def split : Second.Split 12 := ⟨3,8,9,6,2,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00e00f01001100000000100200000000100200300400500600700800000000100200300000000000000100200300000100000100000100200000100200000000000100000000000100000100000000000100000100000000000000100200000000100000000000100000000000000100000100200000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 186, 187, 189, 190, 191, 194, 197, 199, 201, 205, 206, 207, 208, 212, 213, 222, 223, 226, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=232) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 186, 187, 189, 190, 191, 194, 197, 199, 201, 205, 206, 207, 208, 212, 213, 222, 223, 226, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 10702 (start 18) gridRef14x542 := runRef14x542

theorem grid : Lift.gate 233 13 18 frame split 76285
    (Carrier.stop 233 schedule gridRef14x542) = true := by decide +kernel

theorem entered : Lift.Entry rule 76285 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-21,40,41⟩ 232 18 76285
    (Carrier.stop 233 schedule gridRef14x542) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 76285 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 76285 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 183, 185, 186, 187, 189, 190, 191, 194, 197, 199, 201, 205, 206, 207, 208, 212, 213, 222, 223, 226, 227]

theorem transferred : RawEntry witness split 76285 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 76285 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 76285 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=76285) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (76285+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=76285) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 76285 frame ∧
      Highway (fun i => orbit v (76285+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x542
