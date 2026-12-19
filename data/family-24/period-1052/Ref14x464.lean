import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x464 259 0xd00000100200300000000000000100000100200300000000000000100000000000000000100200300400500600000100200000100200000000100200300000000000100000100000100000100200300000100000000000000100200000000100200000100200300400000100000100000100200000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 11104
#last_grid gridRef14x464 runRef14x464

namespace Ref14x464
def rule := Lift.literal 258 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 186, 188, 193, 196, 197, 200, 201, 202, 203, 205, 209, 211, 213, 215, 216, 217, 221, 222, 225, 228, 235, 236, 237, 238, 239, 241, 242, 243, 244, 248, 250, 251, 252, 253, 257]
def split : Second.Split 12 := ⟨6,8,3,3,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,14),.west⟩
def schedule := 0xd00000100200300000000000000100000100200300000000000000100000000000000000100200300400500600000100200000100200000000100200300000000000100000100000100000100200300000100000000000000100200000000100200000100200300400000100000100000100200000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 259 schedule :=
  Lift.checked (k:=258) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 186, 188, 193, 196, 197, 200, 201, 202, 203, 205, 209, 211, 213, 215, 216, 217, 221, 222, 225, 228, 235, 236, 237, 238, 239, 241, 242, 243, 244, 248, 250, 251, 252, 253, 257]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=258) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 186, 188, 193, 196, 197, 200, 201, 202, 203, 205, 209, 211, 213, 215, 216, 217, 221, 222, 225, 228, 235, 236, 237, 238, 239, 241, 242, 243, 244, 248, 250, 251, 252, 253, 257]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 259 schedule 11104 (start 21) gridRef14x464 := runRef14x464

theorem grid : Lift.gate 259 19 21 frame split 93860
    (Carrier.stop 259 schedule gridRef14x464) = true := by decide +kernel

theorem entered : Lift.Entry rule 93860 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-26,43,48⟩ 258 21 93860
    (Carrier.stop 259 schedule gridRef14x464) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93860 ≤ 258 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93860 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 257 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 186, 188, 193, 196, 197, 200, 201, 202, 203, 205, 209, 211, 213, 215, 216, 217, 221, 222, 225, 228, 235, 236, 237, 238, 239, 241, 242, 243, 244, 248, 250, 251, 252, 253, 257]

theorem transferred : RawEntry witness split 93860 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93860 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93860 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=93860) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93860+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=93860) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 258 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93860 frame ∧
      Highway (fun i => orbit v (93860+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=258) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x464
