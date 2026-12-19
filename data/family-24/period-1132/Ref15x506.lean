import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x506 237 0xe00000000000100200000000000100000000000000000000100200300400500000100000000000100000000100200000100000100000000000100200300400500600000100200000000000000100000000100000000100000100000100200000100000100000000000000100200000000100200300400500600000100200300000000000000000100000100000000100000100200300000100200000100000100000000100000100200000100000000100200300000100000000000100200300000000100000000000000000100200300000100000000100000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 26 "" 16384 14629
#last_grid gridRef15x506 runRef15x506

namespace Ref15x506
def rule := Lift.literal 236 [13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 199, 200, 201, 203, 205, 208, 209, 211, 212, 213, 215, 221, 222, 223, 224, 225, 226, 228, 229, 230, 233, 234, 235]
def split : Second.Split 13 := ⟨3,0,2,7,11,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,23),.west⟩
def schedule := 0xe00000000000100200000000000100000000000000000000100200300400500000100000000000100000000100200000100000100000000000100200300400500600000100200000000000000100000000100000000100000100000100200000100000100000000000000100200000000100200300400500600000100200300000000000000000100000100000000100000100200300000100200000100000100000000100000100200000100000000100200300000100000000000100200300000000100000000000000000100200300000100000000100000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 199, 200, 201, 203, 205, 208, 209, 211, 212, 213, 215, 221, 222, 223, 224, 225, 226, 228, 229, 230, 233, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=236) (rs:=[13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 199, 200, 201, 203, 205, 208, 209, 211, 212, 213, 215, 221, 222, 223, 224, 225, 226, 228, 229, 230, 233, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 14629 (start 26) gridRef15x506 := runRef15x506

theorem grid : Lift.gate 237 16 26 frame split 109786
    (Carrier.stop 237 schedule gridRef15x506) = true := by decide +kernel

theorem entered : Lift.Entry rule 109786 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-19,50,47⟩ 236 26 109786
    (Carrier.stop 237 schedule gridRef15x506) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 109786 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 109786 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 199, 200, 201, 203, 205, 208, 209, 211, 212, 213, 215, 221, 222, 223, 224, 225, 226, 228, 229, 230, 233, 234, 235]

theorem transferred : RawEntry witness split 109786 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 109786 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 109786 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=109786) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (109786+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=109786) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 109786 frame ∧
      Highway (fun i => orbit v (109786+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x506
