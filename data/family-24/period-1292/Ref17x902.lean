import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x902 240 0x1001100000100000100200000100000100000100000000000000100200300400500000100200000000000100000000100200300000000100000100200000100000000000000000000100200000100200300400500000100200300000000000000100000100200300400500600700800900000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 12975
#last_grid gridRef17x902 runRef17x902

namespace Ref17x902
def rule := Lift.literal 239 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 192, 193, 194, 195, 196, 197, 199, 202, 204, 205, 209, 210, 212, 213, 214, 217, 223, 224, 225, 226, 228, 230, 232, 235, 237]
def split : Second.Split 15 := ⟨4,0,6,8,13,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1001100000100000100200000100000100000100000000000000100200300400500000100200000000000100000000100200300000000100000100200000100000000000000000000100200000100200300400500000100200300000000000000100000100200300400500600700800900000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 240 schedule :=
  Lift.checked (k:=239) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 192, 193, 194, 195, 196, 197, 199, 202, 204, 205, 209, 210, 212, 213, 214, 217, 223, 224, 225, 226, 228, 230, 232, 235, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=239) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 192, 193, 194, 195, 196, 197, 199, 202, 204, 205, 209, 210, 212, 213, 214, 217, 223, 224, 225, 226, 228, 230, 232, 235, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 240 schedule 12975 (start 21) gridRef17x902 := runRef17x902

theorem grid : Lift.gate 240 15 21 frame split 96871
    (Carrier.stop 240 schedule gridRef17x902) = true := by decide +kernel

theorem entered : Lift.Entry rule 96871 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-22,43,48⟩ 239 21 96871
    (Carrier.stop 240 schedule gridRef17x902) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 96871 ≤ 239 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 96871 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 174, 176, 177, 178, 179, 183, 189, 192, 193, 194, 195, 196, 197, 199, 202, 204, 205, 209, 210, 212, 213, 214, 217, 223, 224, 225, 226, 228, 230, 232, 235, 237]

theorem transferred : RawEntry witness split 96871 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 96871 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 96871 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=96871) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (96871+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=96871) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 239 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 96871 frame ∧
      Highway (fun i => orbit v (96871+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=239) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x902
