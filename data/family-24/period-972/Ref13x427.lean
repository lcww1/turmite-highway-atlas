import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x427 232 0xc00d00e00000100000100000000000100000100000100200300000000000000000100200300000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 11459
#last_grid gridRef13x427 runRef13x427

namespace Ref13x427
def rule := Lift.literal 231 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 210, 211, 212, 213, 214, 218, 220, 222, 223, 224, 226, 228]
def split : Second.Split 11 := ⟨3,5,7,5,4,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,21),.west⟩
def schedule := 0xc00d00e00000100000100000000000100000100000100200300000000000000000100200300000000000100000000000000000100200000000000100000100200300400500600700000100200300000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 210, 211, 212, 213, 214, 218, 220, 222, 223, 224, 226, 228]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=231) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 210, 211, 212, 213, 214, 218, 220, 222, 223, 224, 226, 228]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 11459 (start 20) gridRef13x427 := runRef13x427

theorem grid : Lift.gate 232 16 20 frame split 92402
    (Carrier.stop 232 schedule gridRef13x427) = true := by decide +kernel

theorem entered : Lift.Entry rule 92402 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-17,45,43⟩ 231 20 92402
    (Carrier.stop 232 schedule gridRef13x427) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 92402 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 92402 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 228 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 179, 183, 191, 193, 194, 195, 198, 199, 200, 201, 202, 204, 205, 206, 210, 211, 212, 213, 214, 218, 220, 222, 223, 224, 226, 228]

theorem transferred : RawEntry witness split 92402 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 92402 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 92402 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=92402) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (92402+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=92402) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 92402 frame ∧
      Highway (fun i => orbit v (92402+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x427
