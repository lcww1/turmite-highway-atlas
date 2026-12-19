import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x654 206 0x1000000100200000000000000000000100200000000000100200300000000100200000100200300400000100000100200300400500600000100000100200300400000000000000100000000000000000100200000000000100000100200000000000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 30 "" 16384 5192
#last_grid gridRef17x654 runRef17x654

namespace Ref17x654
def rule := Lift.literal 205 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 143, 146, 148, 149, 150, 153, 154, 155, 156, 157, 159, 160, 161, 162, 167, 169, 176, 178, 183, 186, 187, 191, 192, 193, 196, 197, 198, 199, 200, 201, 204]
def split : Second.Split 15 := ⟨10,1,1,2,12,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0x1000000100200000000000000000000100200000000000100200300000000100200000100200300400000100000100200300400500600000100000100200300400000000000000100000000000000000100200000000000100000100200000000000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 143, 146, 148, 149, 150, 153, 154, 155, 156, 157, 159, 160, 161, 162, 167, 169, 176, 178, 183, 186, 187, 191, 192, 193, 196, 197, 198, 199, 200, 201, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=205) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 143, 146, 148, 149, 150, 153, 154, 155, 156, 157, 159, 160, 161, 162, 167, 169, 176, 178, 183, 186, 187, 191, 192, 193, 196, 197, 198, 199, 200, 201, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 5192 (start 30) gridRef17x654 := runRef17x654

theorem grid : Lift.gate 206 13 30 frame split 71949
    (Carrier.stop 206 schedule gridRef17x654) = true := by decide +kernel

theorem entered : Lift.Entry rule 71949 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-21,54,39⟩ 205 30 71949
    (Carrier.stop 206 schedule gridRef17x654) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 71949 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 71949 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 143, 146, 148, 149, 150, 153, 154, 155, 156, 157, 159, 160, 161, 162, 167, 169, 176, 178, 183, 186, 187, 191, 192, 193, 196, 197, 198, 199, 200, 201, 204]

theorem transferred : RawEntry witness split 71949 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 71949 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 71949 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=71949) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (71949+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=71949) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 71949 frame ∧
      Highway (fun i => orbit v (71949+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x654
