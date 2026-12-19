import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x081 216 0x1000000100000100000000100000100000100000000000100200000100000100200000100000100000100200300400500600700000100200000100200300400500600000000100000000000100200300400000000000000000000100000000000100000000100200000000100200300000100000000100200300000100200000100200300000100000000100000100000100000000000000100200300400500600700000000100200000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 16 "" 16384 5607
#last_grid gridRef17x081 runRef17x081

namespace Ref17x081
def rule := Lift.literal 215 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 189, 191, 193, 196, 198, 201, 202, 203, 205, 207, 209, 210, 212, 214]
def split : Second.Split 15 := ⟨12,8,14,0,5,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0x1000000100000100000000100000100000100000000000100200000100000100200000100000100000100200300400500600700000100200000100200300400500600000000100000000000100200300400000000000000000000100000000000100000000100200000000100200300000100000000100200300000100200000100200300000100000000100000100000100000000000000100200300400500600700000000100200000000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 189, 191, 193, 196, 198, 201, 202, 203, 205, 207, 209, 210, 212, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=215) (rs:=[15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 189, 191, 193, 196, 198, 201, 202, 203, 205, 207, 209, 210, 212, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 5607 (start 16) gridRef17x081 := runRef17x081

theorem grid : Lift.gate 216 26 16 frame split 57892
    (Carrier.stop 216 schedule gridRef17x081) = true := by decide +kernel

theorem entered : Lift.Entry rule 57892 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,32,40⟩ 215 16 57892
    (Carrier.stop 216 schedule gridRef17x081) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57892 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57892 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [15, 32, 49, 66, 83, 99, 100, 101, 102, 103, 106, 107, 115, 116, 117, 118, 120, 122, 124, 125, 127, 131, 134, 138, 139, 141, 145, 146, 149, 150, 152, 153, 154, 156, 157, 158, 159, 160, 161, 166, 167, 168, 170, 171, 178, 181, 189, 191, 193, 196, 198, 201, 202, 203, 205, 207, 209, 210, 212, 214]

theorem transferred : RawEntry witness split 57892 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57892 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57892 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=57892) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57892+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=57892) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57892 frame ∧
      Highway (fun i => orbit v (57892+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x081
