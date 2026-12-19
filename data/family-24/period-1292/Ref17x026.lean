import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x026 249 0x1001101201301401501601701801901a00000000000000100200300400000000100000100200300400500600000100000000000000100000100200300000100200000000000000000000100200000100200300400000000000100200300400000100200300000000100200000000100200000100200000000100200000100000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 27 "" 16384 16002
#last_grid gridRef17x026 runRef17x026

namespace Ref17x026
def rule := Lift.literal 248 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 166, 169, 170, 173, 176, 177, 180, 181, 185, 190, 191, 192, 197, 200, 201, 202, 203, 204, 205, 208, 212, 214, 215, 216, 217, 219, 226, 228, 229, 234, 235, 236, 237]
def split : Second.Split 15 := ⟨0,1,10,12,12,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1001101201301401501601701801901a00000000000000100200300400000000100000100200300400500600000100000000000000100000100200300000100200000000000000000000100200000100200300400000000000100200300400000100200300000000100200000000100200000100200000000100200000100000100000100000000100200300000000100200000100000000000000000100000000000100000100200000000100200300400000000100000100200000000100000000100200000100200300000000000100000000100000000100000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 249 schedule :=
  Lift.checked (k:=248) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 166, 169, 170, 173, 176, 177, 180, 181, 185, 190, 191, 192, 197, 200, 201, 202, 203, 204, 205, 208, 212, 214, 215, 216, 217, 219, 226, 228, 229, 234, 235, 236, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=248) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 166, 169, 170, 173, 176, 177, 180, 181, 185, 190, 191, 192, 197, 200, 201, 202, 203, 204, 205, 208, 212, 214, 215, 216, 217, 219, 226, 228, 229, 234, 235, 236, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 249 schedule 16002 (start 27) gridRef17x026 := runRef17x026

theorem grid : Lift.gate 249 13 27 frame split 111437
    (Carrier.stop 249 schedule gridRef17x026) = true := by decide +kernel

theorem entered : Lift.Entry rule 111437 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-21,42,51⟩ 248 27 111437
    (Carrier.stop 249 schedule gridRef17x026) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 111437 ≤ 248 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 111437 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 105, 106, 108, 109, 111, 112, 113, 117, 120, 121, 123, 124, 127, 129, 130, 135, 136, 139, 141, 142, 143, 145, 146, 147, 148, 149, 151, 154, 155, 159, 160, 162, 164, 166, 169, 170, 173, 176, 177, 180, 181, 185, 190, 191, 192, 197, 200, 201, 202, 203, 204, 205, 208, 212, 214, 215, 216, 217, 219, 226, 228, 229, 234, 235, 236, 237]

theorem transferred : RawEntry witness split 111437 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 111437 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 111437 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=111437) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (111437+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=111437) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 248 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 111437 frame ∧
      Highway (fun i => orbit v (111437+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=248) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x026
