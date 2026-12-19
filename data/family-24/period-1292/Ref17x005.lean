import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x005 237 0x1001100000000000000000100000100000000100000000000100000000100200300000000100200000100200000100000000000000000100000100200000100200300400000100000100000000000000000000100200000100000000100000100200000000100200300000100000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 20683
#last_grid gridRef17x005 runRef17x005

namespace Ref17x005
def rule := Lift.literal 236 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 166, 170, 171, 174, 176, 177, 179, 182, 183, 184, 185, 186, 187, 189, 191, 196, 199, 201, 202, 203, 204, 205, 207, 210, 213, 214, 218, 219, 221, 222, 223, 225, 226, 228, 230, 231, 232, 233, 234]
def split : Second.Split 15 := ⟨0,0,5,12,13,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1001100000000000000000100000100000000100000000000100000000100200300000000100200000100200000100000000000000000100000100200000100200300400000100000100000000000000000000100200000100000000100000100200000000100200300000100000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 166, 170, 171, 174, 176, 177, 179, 182, 183, 184, 185, 186, 187, 189, 191, 196, 199, 201, 202, 203, 204, 205, 207, 210, 213, 214, 218, 219, 221, 222, 223, 225, 226, 228, 230, 231, 232, 233, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=236) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 166, 170, 171, 174, 176, 177, 179, 182, 183, 184, 185, 186, 187, 189, 191, 196, 199, 201, 202, 203, 204, 205, 207, 210, 213, 214, 218, 219, 221, 222, 223, 225, 226, 228, 230, 231, 232, 233, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 20683 (start 25) gridRef17x005 := runRef17x005

theorem grid : Lift.gate 237 14 25 frame split 132543
    (Carrier.stop 237 schedule gridRef17x005) = true := by decide +kernel

theorem entered : Lift.Entry rule 132543 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-21,47,51⟩ 236 25 132543
    (Carrier.stop 237 schedule gridRef17x005) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 132543 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 132543 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 166, 170, 171, 174, 176, 177, 179, 182, 183, 184, 185, 186, 187, 189, 191, 196, 199, 201, 202, 203, 204, 205, 207, 210, 213, 214, 218, 219, 221, 222, 223, 225, 226, 228, 230, 231, 232, 233, 234]

theorem transferred : RawEntry witness split 132543 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 132543 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 132543 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=132543) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (132543+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=132543) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 132543 frame ∧
      Highway (fun i => orbit v (132543+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x005
