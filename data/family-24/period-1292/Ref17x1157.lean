import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1157 236 0x1001100000100200300000100000100200300000100200000000000000000100200000000100000000000000100000100200000100000000000000000100000000100000000000100000000000100000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 19 "" 16384 12015
#last_grid gridRef17x1157 runRef17x1157

namespace Ref17x1157
def rule := Lift.literal 235 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 185, 186, 187, 189, 190, 191, 193, 194, 196, 197, 198, 199, 200, 202, 205, 207, 208, 209, 210, 212, 213, 216, 217, 218, 219, 220, 223, 227, 229, 233]
def split : Second.Split 15 := ⟨7,11,10,5,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1001100000100200300000100000100200300000100200000000000000000100200000000100000000000000100000100200000100000000000000000100000000100000000000100000000000100000100200000100200000100000100000000000000100000100200000000100000100200300400500600700000000000000000100200300400500600000100200300000000000100200300400500600000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 185, 186, 187, 189, 190, 191, 193, 194, 196, 197, 198, 199, 200, 202, 205, 207, 208, 209, 210, 212, 213, 216, 217, 218, 219, 220, 223, 227, 229, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=235) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 185, 186, 187, 189, 190, 191, 193, 194, 196, 197, 198, 199, 200, 202, 205, 207, 208, 209, 210, 212, 213, 216, 217, 218, 219, 220, 223, 227, 229, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 12015 (start 19) gridRef17x1157 := runRef17x1157

theorem grid : Lift.gate 236 13 19 frame split 93931
    (Carrier.stop 236 schedule gridRef17x1157) = true := by decide +kernel

theorem entered : Lift.Entry rule 93931 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,39,45⟩ 235 19 93931
    (Carrier.stop 236 schedule gridRef17x1157) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 93931 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 93931 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 137, 138, 139, 143, 150, 151, 152, 153, 154, 162, 164, 165, 168, 170, 171, 172, 173, 175, 177, 180, 183, 185, 186, 187, 189, 190, 191, 193, 194, 196, 197, 198, 199, 200, 202, 205, 207, 208, 209, 210, 212, 213, 216, 217, 218, 219, 220, 223, 227, 229, 233]

theorem transferred : RawEntry witness split 93931 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 93931 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 93931 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=93931) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (93931+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=93931) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 93931 frame ∧
      Highway (fun i => orbit v (93931+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1157
