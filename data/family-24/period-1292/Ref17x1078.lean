import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1078 244 0x1001100000000000100000000100000000000100200000000100200000100000000000000100000100200000000100000100200000100200300000100200000100200300000000000100200300400000000100200300400000000000000000100000000100200300400500000000000000100000100000100000000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 16029
#last_grid gridRef17x1078 runRef17x1078

namespace Ref17x1078
def rule := Lift.literal 243 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 163, 165, 167, 169, 170, 171, 172, 178, 179, 181, 182, 183, 184, 185, 190, 191, 196, 197, 198, 202, 205, 209, 212, 214, 215, 218, 220, 221, 222, 223, 225, 228, 229, 232, 233, 234, 236, 237, 239, 240, 241]
def split : Second.Split 15 := ⟨4,11,6,8,2,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0x1001100000000000100000000100000000000100200000000100200000100000000000000100000100200000000100000100200000100200300000100200000100200300000000000100200300400000000100200300400000000000000000100000000100200300400500000000000000100000100000100000000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 163, 165, 167, 169, 170, 171, 172, 178, 179, 181, 182, 183, 184, 185, 190, 191, 196, 197, 198, 202, 205, 209, 212, 214, 215, 218, 220, 221, 222, 223, 225, 228, 229, 232, 233, 234, 236, 237, 239, 240, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 163, 165, 167, 169, 170, 171, 172, 178, 179, 181, 182, 183, 184, 185, 190, 191, 196, 197, 198, 202, 205, 209, 212, 214, 215, 218, 220, 221, 222, 223, 225, 228, 229, 232, 233, 234, 236, 237, 239, 240, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 16029 (start 22) gridRef17x1078 := runRef17x1078

theorem grid : Lift.gate 244 13 22 frame split 111835
    (Carrier.stop 244 schedule gridRef17x1078) = true := by decide +kernel

theorem entered : Lift.Entry rule 111835 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-22,45,51⟩ 243 22 111835
    (Carrier.stop 244 schedule gridRef17x1078) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 111835 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 111835 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 163, 165, 167, 169, 170, 171, 172, 178, 179, 181, 182, 183, 184, 185, 190, 191, 196, 197, 198, 202, 205, 209, 212, 214, 215, 218, 220, 221, 222, 223, 225, 228, 229, 232, 233, 234, 236, 237, 239, 240, 241]

theorem transferred : RawEntry witness split 111835 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 111835 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 111835 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=111835) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (111835+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=111835) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 111835 frame ∧
      Highway (fun i => orbit v (111835+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1078
