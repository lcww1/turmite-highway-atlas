import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x526 234 0x1001100000100200000000100000100200000100200000100200300000100000000100200300400500600700800000100000000100000100000100000100200000100200000000100000100000000000000100200000100200000000000000100200000100000100200000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 12942
#last_grid gridRef17x526 runRef17x526

namespace Ref17x526
def rule := Lift.literal 233 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 194, 196, 198, 200, 201, 203, 212, 213, 215, 219, 222, 225, 227, 228, 231]
def split : Second.Split 15 := ⟨2,4,14,10,9,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-9),.east⟩
def schedule := 0x1001100000100200000000100000100200000100200000100200300000100000000100200300400500600700800000100000000100000100000100000100200000100200000000100000100000000000000100200000100200000000000000100200000100000100200000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 234 schedule :=
  Lift.checked (k:=233) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 194, 196, 198, 200, 201, 203, 212, 213, 215, 219, 222, 225, 227, 228, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=233) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 194, 196, 198, 200, 201, 203, 212, 213, 215, 219, 222, 225, 227, 228, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 234 schedule 12942 (start 25) gridRef17x526 := runRef17x526

theorem grid : Lift.gate 234 20 25 frame split 84406
    (Carrier.stop 234 schedule gridRef17x526) = true := by decide +kernel

theorem entered : Lift.Entry rule 84406 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-17,43,37⟩ 233 25 84406
    (Carrier.stop 234 schedule gridRef17x526) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84406 ≤ 233 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84406 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 194, 196, 198, 200, 201, 203, 212, 213, 215, 219, 222, 225, 227, 228, 231]

theorem transferred : RawEntry witness split 84406 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84406 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84406 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=84406) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84406+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=84406) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 233 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84406 frame ∧
      Highway (fun i => orbit v (84406+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=233) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x526
