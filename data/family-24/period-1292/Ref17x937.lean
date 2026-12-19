import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x937 194 0x1000000000000100200300000000000000000100200000100200300400000000100200300400500600700000100000000000000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 7459
#last_grid gridRef17x937 runRef17x937

namespace Ref17x937
def rule := Lift.literal 193 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 161, 162, 163, 165, 173, 174, 179, 182, 183, 184, 185, 186, 190, 191, 192]
def split : Second.Split 15 := ⟨8,11,6,4,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1000000000000100200300000000000000000100200000100200300400000000100200300400500600700000100000000000000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 194 schedule :=
  Lift.checked (k:=193) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 161, 162, 163, 165, 173, 174, 179, 182, 183, 184, 185, 186, 190, 191, 192]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=193) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 161, 162, 163, 165, 173, 174, 179, 182, 183, 184, 185, 186, 190, 191, 192]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 194 schedule 7459 (start 19) gridRef17x937 := runRef17x937

theorem grid : Lift.gate 194 13 19 frame split 74535
    (Carrier.stop 194 schedule gridRef17x937) = true := by decide +kernel

theorem entered : Lift.Entry rule 74535 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,36,47⟩ 193 19 74535
    (Carrier.stop 194 schedule gridRef17x937) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74535 ≤ 193 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74535 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 192 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 161, 162, 163, 165, 173, 174, 179, 182, 183, 184, 185, 186, 190, 191, 192]

theorem transferred : RawEntry witness split 74535 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74535 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74535 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=74535) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74535+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=74535) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 193 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74535 frame ∧
      Highway (fun i => orbit v (74535+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=193) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x937
