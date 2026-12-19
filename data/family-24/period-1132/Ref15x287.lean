import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x287 228 0xe00f00000100200000000000100000000000100200000000000100000100200300000100200300000000000000100000100000100000000100200300400000100200000100000100000100200000000100200000000000000000000000000100000100200300400000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 10688
#last_grid gridRef15x287 runRef15x287

namespace Ref15x287
def rule := Lift.literal 227 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 163, 165, 166, 167, 168, 169, 170, 171, 172, 175, 176, 179, 181, 183, 186, 191, 192, 194, 196, 198, 199, 200, 201, 205, 209, 211, 212, 213, 216, 217, 218, 220, 221, 222, 225]
def split : Second.Split 13 := ⟨9,3,6,1,8,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xe00f00000100200000000000100000000000100200000000000100000100200300000100200300000000000000100000100000100000000100200300400000100200000100000100000100200000000100200000000000000000000000000100000100200300400000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 163, 165, 166, 167, 168, 169, 170, 171, 172, 175, 176, 179, 181, 183, 186, 191, 192, 194, 196, 198, 199, 200, 201, 205, 209, 211, 212, 213, 216, 217, 218, 220, 221, 222, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=227) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 163, 165, 166, 167, 168, 169, 170, 171, 172, 175, 176, 179, 181, 183, 186, 191, 192, 194, 196, 198, 199, 200, 201, 205, 209, 211, 212, 213, 216, 217, 218, 220, 221, 222, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 10688 (start 23) gridRef15x287 := runRef15x287

theorem grid : Lift.gate 228 14 23 frame split 70125
    (Carrier.stop 228 schedule gridRef15x287) = true := by decide +kernel

theorem entered : Lift.Entry rule 70125 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-16,39,36⟩ 227 23 70125
    (Carrier.stop 228 schedule gridRef15x287) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70125 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70125 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 163, 165, 166, 167, 168, 169, 170, 171, 172, 175, 176, 179, 181, 183, 186, 191, 192, 194, 196, 198, 199, 200, 201, 205, 209, 211, 212, 213, 216, 217, 218, 220, 221, 222, 225]

theorem transferred : RawEntry witness split 70125 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70125 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70125 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=70125) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70125+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=70125) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70125 frame ∧
      Highway (fun i => orbit v (70125+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x287
