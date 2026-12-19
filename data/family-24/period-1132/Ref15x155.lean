import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x155 232 0xe00f01000000000000000100200300400000000100200000100000100200000100200300400000100200300000100200300000100200300000100000100200300000000000000000100200300400000100000000000100200000000000000000000000100000100000100000100000100200000000100000100200000000000100200300400500600700000000000000000100000100200000000000100000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 11620
#last_grid gridRef15x155 runRef15x155

namespace Ref15x155
def rule := Lift.literal 231 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 128, 129, 130, 133, 135, 136, 137, 138, 139, 147, 148, 149, 152, 154, 155, 158, 160, 162, 164, 166, 167, 168, 169, 170, 171, 172, 175, 176, 177, 179, 184, 185, 186, 187, 188, 192, 194, 198, 202, 206, 211, 214, 216, 219, 220, 225, 226, 227, 228]
def split : Second.Split 13 := ⟨0,11,1,10,0,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xe00f01000000000000000100200300400000000100200000100000100200000100200300400000100200300000100200300000100200300000100000100200300000000000000000100200300400000100000000000100200000000000000000000000100000100000100000100000100200000000100000100200000000000100200300400500600700000000000000000100000100200000000000100000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 128, 129, 130, 133, 135, 136, 137, 138, 139, 147, 148, 149, 152, 154, 155, 158, 160, 162, 164, 166, 167, 168, 169, 170, 171, 172, 175, 176, 177, 179, 184, 185, 186, 187, 188, 192, 194, 198, 202, 206, 211, 214, 216, 219, 220, 225, 226, 227, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=231) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 128, 129, 130, 133, 135, 136, 137, 138, 139, 147, 148, 149, 152, 154, 155, 158, 160, 162, 164, 166, 167, 168, 169, 170, 171, 172, 175, 176, 177, 179, 184, 185, 186, 187, 188, 192, 194, 198, 202, 206, 211, 214, 216, 219, 220, 225, 226, 227, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 11620 (start 20) gridRef15x155 := runRef15x155

theorem grid : Lift.gate 232 13 20 frame split 98617
    (Carrier.stop 232 schedule gridRef15x155) = true := by decide +kernel

theorem entered : Lift.Entry rule 98617 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,51,44⟩ 231 20 98617
    (Carrier.stop 232 schedule gridRef15x155) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 98617 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 98617 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 128, 129, 130, 133, 135, 136, 137, 138, 139, 147, 148, 149, 152, 154, 155, 158, 160, 162, 164, 166, 167, 168, 169, 170, 171, 172, 175, 176, 177, 179, 184, 185, 186, 187, 188, 192, 194, 198, 202, 206, 211, 214, 216, 219, 220, 225, 226, 227, 228]

theorem transferred : RawEntry witness split 98617 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 98617 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 98617 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=98617) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (98617+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=98617) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 98617 frame ∧
      Highway (fun i => orbit v (98617+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x155
