import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x189 243 0x1000000000100000000100000000100200000100000100200000100200000100200300000100200300000100200000000000000100200300400000000000000100200000100000000000100200000100200300000100000000100200000000000100000000100200300000000100000000000000100200300000100200300400500600000000000100200000100200000100000000100200300000100000100200300400500600000000000100000000000100200300400000000000000100200300000100200000100200000100000100000000100200000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 20 "" 16384 9846
#last_grid gridRef17x189 runRef17x189

namespace Ref17x189
def rule := Lift.literal 242 [15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 194, 195, 196, 198, 201, 202, 203, 204, 209, 210, 211, 212, 215, 219, 223, 226, 229, 231, 234, 235, 237, 238, 240, 241]
def split : Second.Split 15 := ⟨0,11,13,12,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,13),.north⟩
def schedule := 0x1000000000100000000100000000100200000100000100200000100200000100200300000100200300000100200000000000000100200300400000000000000100200000100000000000100200000100200300000100000000100200000000000100000000100200300000000100000000000000100200300000100200300400500600000000000100200000100200000100000000100200300000100000100200300400500600000000000100000000000100200300400000000000000100200300000100200000100200000100000100000000100200000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 194, 195, 196, 198, 201, 202, 203, 204, 209, 210, 211, 212, 215, 219, 223, 226, 229, 231, 234, 235, 237, 238, 240, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=242) (rs:=[15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 194, 195, 196, 198, 201, 202, 203, 204, 209, 210, 211, 212, 215, 219, 223, 226, 229, 231, 234, 235, 237, 238, 240, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 9846 (start 20) gridRef17x189 := runRef17x189

theorem grid : Lift.gate 243 18 20 frame split 80539
    (Carrier.stop 243 schedule gridRef17x189) = true := by decide +kernel

theorem entered : Lift.Entry rule 80539 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-13,44,33⟩ 242 20 80539
    (Carrier.stop 243 schedule gridRef17x189) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80539 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80539 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 194, 195, 196, 198, 201, 202, 203, 204, 209, 210, 211, 212, 215, 219, 223, 226, 229, 231, 234, 235, 237, 238, 240, 241]

theorem transferred : RawEntry witness split 80539 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80539 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80539 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=80539) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80539+i)) 1292 (2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=80539) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 80539 frame ∧
      Highway (fun i => orbit v (80539+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x189
