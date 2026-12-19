import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x894 237 0x1001100000100200300000100200000100200000100200300400500600700800900000100000000000100200300000000100000100000100000100000000000000100000000000100000100200000100000100200000100200000100200000000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 16794
#last_grid gridRef17x894 runRef17x894

namespace Ref17x894
def rule := Lift.literal 236 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 177, 180, 183, 185, 188, 190, 191, 192, 194, 195, 196, 197, 199, 201, 203, 205, 206, 210, 211, 212, 214, 224, 227, 230, 234]
def split : Second.Split 15 := ⟨3,13,14,9,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-9),.east⟩
def schedule := 0x1001100000100200300000100200000100200000100200300400500600700800900000100000000000100200300000000100000100000100000100000000000000100000000000100000100200000100000100200000100200000100200000000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 177, 180, 183, 185, 188, 190, 191, 192, 194, 195, 196, 197, 199, 201, 203, 205, 206, 210, 211, 212, 214, 224, 227, 230, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=236) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 177, 180, 183, 185, 188, 190, 191, 192, 194, 195, 196, 197, 199, 201, 203, 205, 206, 210, 211, 212, 214, 224, 227, 230, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 16794 (start 23) gridRef17x894 := runRef17x894

theorem grid : Lift.gate 237 24 23 frame split 110442
    (Carrier.stop 237 schedule gridRef17x894) = true := by decide +kernel

theorem entered : Lift.Entry rule 110442 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-21,42,46⟩ 236 23 110442
    (Carrier.stop 237 schedule gridRef17x894) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 110442 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 110442 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 177, 180, 183, 185, 188, 190, 191, 192, 194, 195, 196, 197, 199, 201, 203, 205, 206, 210, 211, 212, 214, 224, 227, 230, 234]

theorem transferred : RawEntry witness split 110442 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 110442 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 110442 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=110442) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (110442+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=110442) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 110442 frame ∧
      Highway (fun i => orbit v (110442+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x894
