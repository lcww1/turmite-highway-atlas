import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x625 246 0x1001100000100200000000000100000000000100200000100000000000100200000100200000000100000100200300400500600700000100200000100200300400500000000000000100200000000100200300000000100000000100000000000100200300400500600700800000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 34 "" 16384 18915
#last_grid gridRef17x625 runRef17x625

namespace Ref17x625
def rule := Lift.literal 245 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 182, 183, 184, 186, 187, 189, 190, 194, 195, 198, 199, 200, 201, 207, 210, 218, 220, 221, 224, 227, 228, 229, 231, 234, 235, 236, 238, 239, 240, 243]
def split : Second.Split 15 := ⟨2,11,1,10,2,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-10),.east⟩
def schedule := 0x1001100000100200000000000100000000000100200000100000000000100200000100200000000100000100200300400500600700000100200000100200300400500000000000000100200000000100200300000000100000000100000000000100200300400500600700800000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 246 schedule :=
  Lift.checked (k:=245) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 182, 183, 184, 186, 187, 189, 190, 194, 195, 198, 199, 200, 201, 207, 210, 218, 220, 221, 224, 227, 228, 229, 231, 234, 235, 236, 238, 239, 240, 243]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=245) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 182, 183, 184, 186, 187, 189, 190, 194, 195, 198, 199, 200, 201, 207, 210, 218, 220, 221, 224, 227, 228, 229, 231, 234, 235, 236, 238, 239, 240, 243]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 246 schedule 18915 (start 34) gridRef17x625 := runRef17x625

theorem grid : Lift.gate 246 19 34 frame split 127324
    (Carrier.stop 246 schedule gridRef17x625) = true := by decide +kernel

theorem entered : Lift.Entry rule 127324 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-30,-17,60,43⟩ 245 34 127324
    (Carrier.stop 246 schedule gridRef17x625) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 127324 ≤ 245 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 127324 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 243 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 182, 183, 184, 186, 187, 189, 190, 194, 195, 198, 199, 200, 201, 207, 210, 218, 220, 221, 224, 227, 228, 229, 231, 234, 235, 236, 238, 239, 240, 243]

theorem transferred : RawEntry witness split 127324 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 127324 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 127324 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=127324) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (127324+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=127324) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 245 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 127324 frame ∧
      Highway (fun i => orbit v (127324+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=245) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x625
