import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x577 230 0xe00000100200000100200000100200000100200300000100200000100000000100200000100200300000000100000100000100000000100200000100000100000000100200300400500600000000000100000100000000100000000100200300000100000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 29 "" 16384 10127
#last_grid gridRef15x577 runRef15x577

namespace Ref15x577
def rule := Lift.literal 229 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 165, 169, 170, 172, 173, 175, 177, 178, 179, 186, 187, 189, 191, 194, 195, 197, 199, 201, 202, 206, 209, 210, 212, 215, 219, 222, 225, 228]
def split : Second.Split 13 := ⟨7,6,10,3,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100200000100200000100200000100200300000100200000100000000100200000100200300000000100000100000100000000100200000100000100000000100200300400500600000000000100000100000000100000000100200300000100000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 165, 169, 170, 172, 173, 175, 177, 178, 179, 186, 187, 189, 191, 194, 195, 197, 199, 201, 202, 206, 209, 210, 212, 215, 219, 222, 225, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=229) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 165, 169, 170, 172, 173, 175, 177, 178, 179, 186, 187, 189, 191, 194, 195, 197, 199, 201, 202, 206, 209, 210, 212, 215, 219, 222, 225, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 10127 (start 29) gridRef15x577 := runRef15x577

theorem grid : Lift.gate 230 13 29 frame split 70219
    (Carrier.stop 230 schedule gridRef15x577) = true := by decide +kernel

theorem entered : Lift.Entry rule 70219 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-14,42,32⟩ 229 29 70219
    (Carrier.stop 230 schedule gridRef15x577) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70219 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70219 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 165, 169, 170, 172, 173, 175, 177, 178, 179, 186, 187, 189, 191, 194, 195, 197, 199, 201, 202, 206, 209, 210, 212, 215, 219, 222, 225, 228]

theorem transferred : RawEntry witness split 70219 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70219 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70219 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=70219) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70219+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=70219) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70219 frame ∧
      Highway (fun i => orbit v (70219+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x577
