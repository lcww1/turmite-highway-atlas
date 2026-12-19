import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x978 241 0x1000000100000000000100200000100200000000100000100200000100000100000100200300000000100000100200300000000100000100200300400000000100000000100000000100000000100000000100200000000000100200300400000100000000100000100200300400000000100200000100000000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 19161
#last_grid gridRef17x978 runRef17x978

namespace Ref17x978
def rule := Lift.literal 240 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 183, 184, 187, 188, 190, 191, 193, 194, 196, 197, 199, 200, 205, 207, 208, 212, 214, 215, 219, 221, 223, 226, 228, 229, 232, 235, 236, 237, 239]
def split : Second.Split 15 := ⟨4,5,2,8,8,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0x1000000100000000000100200000100200000000100000100200000100000100000100200300000000100000100200300000000100000100200300400000000100000000100000000100000000100000000100200000000000100200300400000100000000100000100200300400000000100200000100000000100000100200000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 183, 184, 187, 188, 190, 191, 193, 194, 196, 197, 199, 200, 205, 207, 208, 212, 214, 215, 219, 221, 223, 226, 228, 229, 232, 235, 236, 237, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=240) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 183, 184, 187, 188, 190, 191, 193, 194, 196, 197, 199, 200, 205, 207, 208, 212, 214, 215, 219, 221, 223, 226, 228, 229, 232, 235, 236, 237, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 19161 (start 22) gridRef17x978 := runRef17x978

theorem grid : Lift.gate 241 13 22 frame split 126103
    (Carrier.stop 241 schedule gridRef17x978) = true := by decide +kernel

theorem entered : Lift.Entry rule 126103 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-22,45,50⟩ 240 22 126103
    (Carrier.stop 241 schedule gridRef17x978) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 126103 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 126103 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 158, 160, 161, 163, 166, 167, 172, 174, 175, 177, 182, 183, 184, 187, 188, 190, 191, 193, 194, 196, 197, 199, 200, 205, 207, 208, 212, 214, 215, 219, 221, 223, 226, 228, 229, 232, 235, 236, 237, 239]

theorem transferred : RawEntry witness split 126103 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 126103 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 126103 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=126103) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (126103+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=126103) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 126103 frame ∧
      Highway (fun i => orbit v (126103+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x978
