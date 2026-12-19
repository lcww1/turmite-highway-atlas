import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1181 235 0x1001100000100000100000000100000100200300400000100000000000100000000000000000000100200300000100200000000000000100000000000100000000100200300400500000100000000100200300000100200000100200300400000100000000100000100200000100000100000100000100000000100200000100000100200000100000000100000000100000000000000000000000100200300400500600000100000000100000000000100200000000000100200000000000100200300400500600000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 28 "" 16384 19877
#last_grid gridRef17x1181 runRef17x1181

namespace Ref17x1181
def rule := Lift.literal 234 [15, 32, 49, 66, 83, 99, 101, 108, 109, 110, 113, 114, 115, 118, 119, 120, 122, 123, 125, 132, 133, 134, 135, 136, 137, 138, 140, 141, 143, 144, 146, 149, 151, 154, 155, 157, 159, 161, 163, 166, 168, 169, 171, 176, 179, 183, 184, 186, 192, 193, 195, 196, 197, 199, 200, 201, 202, 205, 209, 210, 211, 212, 213, 214, 216, 217, 218, 220, 225, 227, 228, 230, 232]
def split : Second.Split 15 := ⟨7,10,2,5,3,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,14),.north⟩
def schedule := 0x1001100000100000100000000100000100200300400000100000000000100000000000000000000100200300000100200000000000000100000000000100000000100200300400500000100000000100200300000100200000100200300400000100000000100000100200000100000100000100000100000000100200000100000100200000100000000100000000100000000000000000000000100200300400500600000100000000100000000000100200000000000100200000000000100200300400500600000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[15, 32, 49, 66, 83, 99, 101, 108, 109, 110, 113, 114, 115, 118, 119, 120, 122, 123, 125, 132, 133, 134, 135, 136, 137, 138, 140, 141, 143, 144, 146, 149, 151, 154, 155, 157, 159, 161, 163, 166, 168, 169, 171, 176, 179, 183, 184, 186, 192, 193, 195, 196, 197, 199, 200, 201, 202, 205, 209, 210, 211, 212, 213, 214, 216, 217, 218, 220, 225, 227, 228, 230, 232]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=234) (rs:=[15, 32, 49, 66, 83, 99, 101, 108, 109, 110, 113, 114, 115, 118, 119, 120, 122, 123, 125, 132, 133, 134, 135, 136, 137, 138, 140, 141, 143, 144, 146, 149, 151, 154, 155, 157, 159, 161, 163, 166, 168, 169, 171, 176, 179, 183, 184, 186, 192, 193, 195, 196, 197, 199, 200, 201, 202, 205, 209, 210, 211, 212, 213, 214, 216, 217, 218, 220, 225, 227, 228, 230, 232]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 19877 (start 28) gridRef17x1181 := runRef17x1181

theorem grid : Lift.gate 235 23 28 frame split 182573
    (Carrier.stop 235 schedule gridRef17x1181) = true := by decide +kernel

theorem entered : Lift.Entry rule 182573 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-34,57,60⟩ 234 28 182573
    (Carrier.stop 235 schedule gridRef17x1181) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 182573 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 182573 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 232 [15, 32, 49, 66, 83, 99, 101, 108, 109, 110, 113, 114, 115, 118, 119, 120, 122, 123, 125, 132, 133, 134, 135, 136, 137, 138, 140, 141, 143, 144, 146, 149, 151, 154, 155, 157, 159, 161, 163, 166, 168, 169, 171, 176, 179, 183, 184, 186, 192, 193, 195, 196, 197, 199, 200, 201, 202, 205, 209, 210, 211, 212, 213, 214, 216, 217, 218, 220, 225, 227, 228, 230, 232]

theorem transferred : RawEntry witness split 182573 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 182573 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 182573 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=182573) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (182573+i)) 1292 (2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=182573) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 182573 frame ∧
      Highway (fun i => orbit v (182573+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1181
