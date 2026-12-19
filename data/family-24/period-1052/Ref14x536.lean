import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x536 243 0xd00e00f00000000100200300000100000100200000000100000100200000000100000100200300000000000000000100200000000100200300400500000100000000000100000000000100200000100200300400000000000100200000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 9709
#last_grid gridRef14x536 runRef14x536

namespace Ref14x536
def rule := Lift.literal 242 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 185, 186, 191, 194, 195, 196, 198, 199, 200, 202, 208, 209, 212, 213, 214, 215, 216, 220, 222, 223, 226, 228, 229, 232, 234, 238, 239]
def split : Second.Split 12 := ⟨6,2,9,3,8,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xd00e00f00000000100200300000100000100200000000100000100200000000100000100200300000000000000000100200000000100200300400500000100000000000100000000000100200000100200300400000000000100200000100200300400000100200000100000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 185, 186, 191, 194, 195, 196, 198, 199, 200, 202, 208, 209, 212, 213, 214, 215, 216, 220, 222, 223, 226, 228, 229, 232, 234, 238, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=242) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 185, 186, 191, 194, 195, 196, 198, 199, 200, 202, 208, 209, 212, 213, 214, 215, 216, 220, 222, 223, 226, 228, 229, 232, 234, 238, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 9709 (start 19) gridRef14x536 := runRef14x536

theorem grid : Lift.gate 243 16 19 frame split 83954
    (Carrier.stop 243 schedule gridRef14x536) = true := by decide +kernel

theorem entered : Lift.Entry rule 83954 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-29,39,47⟩ 242 19 83954
    (Carrier.stop 243 schedule gridRef14x536) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83954 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83954 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 173, 176, 181, 184, 185, 186, 191, 194, 195, 196, 198, 199, 200, 202, 208, 209, 212, 213, 214, 215, 216, 220, 222, 223, 226, 228, 229, 232, 234, 238, 239]

theorem transferred : RawEntry witness split 83954 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83954 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83954 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=83954) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83954+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=83954) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83954 frame ∧
      Highway (fun i => orbit v (83954+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x536
