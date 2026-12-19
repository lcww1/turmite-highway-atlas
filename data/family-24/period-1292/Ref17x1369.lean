import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1369 233 0x1001100000100000000100000100000100000000000100000100000100000000000100200300000000100000000100000000000000000000000100000000000100200000000100000000100000000000100000100200300000000100200000000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 20 "" 16384 13247
#last_grid gridRef17x1369 runRef17x1369

namespace Ref17x1369
def rule := Lift.literal 232 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 188, 191, 192, 193, 195, 196, 197, 198, 199, 200, 201, 203, 204, 206, 207, 211, 212, 213, 215, 217, 219, 220, 221, 223, 225, 227, 228, 230]
def split : Second.Split 15 := ⟨6,12,6,6,1,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0x1001100000100000000100000100000100000000000100000100000100000000000100200300000000100000000100000000000000000000000100000000000100200000000100000000100000000000100000100200300000000100200000000000000100200000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 188, 191, 192, 193, 195, 196, 197, 198, 199, 200, 201, 203, 204, 206, 207, 211, 212, 213, 215, 217, 219, 220, 221, 223, 225, 227, 228, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=232) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 188, 191, 192, 193, 195, 196, 197, 198, 199, 200, 201, 203, 204, 206, 207, 211, 212, 213, 215, 217, 219, 220, 221, 223, 225, 227, 228, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 13247 (start 20) gridRef17x1369 := runRef17x1369

theorem grid : Lift.gate 233 13 20 frame split 95903
    (Carrier.stop 233 schedule gridRef17x1369) = true := by decide +kernel

theorem entered : Lift.Entry rule 95903 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-20,37,46⟩ 232 20 95903
    (Carrier.stop 233 schedule gridRef17x1369) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95903 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95903 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 167, 168, 169, 170, 173, 174, 178, 180, 181, 182, 184, 185, 187, 188, 191, 192, 193, 195, 196, 197, 198, 199, 200, 201, 203, 204, 206, 207, 211, 212, 213, 215, 217, 219, 220, 221, 223, 225, 227, 228, 230]

theorem transferred : RawEntry witness split 95903 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95903 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95903 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=95903) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95903+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=95903) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95903 frame ∧
      Highway (fun i => orbit v (95903+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1369
