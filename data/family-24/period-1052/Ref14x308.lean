import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x308 246 0xd00000100200300000000000100000100200000100000000000100000000100000000000000100000100200000100200300400500600700000000100000100200300000100000100000000000100200000100000100000000000000100000100000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 9691
#last_grid gridRef14x308 runRef14x308

namespace Ref14x308
def rule := Lift.literal 245 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 205, 207, 208, 216, 219, 221, 222, 223, 224, 226, 227, 229, 230, 231, 233, 236, 238, 239, 240, 244]
def split : Second.Split 12 := ⟨2,1,9,7,9,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xd00000100200300000000000100000100200000100000000000100000000100000000000000100000100200000100200300400500600700000000100000100200300000100000100000000000100200000100000100000000000000100000100000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 246 schedule :=
  Lift.checked (k:=245) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 205, 207, 208, 216, 219, 221, 222, 223, 224, 226, 227, 229, 230, 231, 233, 236, 238, 239, 240, 244]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=245) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 205, 207, 208, 216, 219, 221, 222, 223, 224, 226, 227, 229, 230, 231, 233, 236, 238, 239, 240, 244]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 246 schedule 9691 (start 22) gridRef14x308 := runRef14x308

theorem grid : Lift.gate 246 16 22 frame split 85450
    (Carrier.stop 246 schedule gridRef14x308) = true := by decide +kernel

theorem entered : Lift.Entry rule 85450 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-27,42,45⟩ 245 22 85450
    (Carrier.stop 246 schedule gridRef14x308) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85450 ≤ 245 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85450 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 244 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 183, 185, 186, 187, 188, 190, 192, 195, 196, 197, 199, 201, 205, 207, 208, 216, 219, 221, 222, 223, 224, 226, 227, 229, 230, 231, 233, 236, 238, 239, 240, 244]

theorem transferred : RawEntry witness split 85450 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85450 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85450 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=85450) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85450+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=85450) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 245 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85450 frame ∧
      Highway (fun i => orbit v (85450+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=245) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x308
