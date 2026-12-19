import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x350 244 0x1001100000000100000000100000000000100200300400000100000000000100200000100200000100000100000100200300000000100200300400000000100000000100200300000000100000000100200300400000000000000000000100200300000100000100000000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 26 "" 16384 17118
#last_grid gridRef17x350 runRef17x350

namespace Ref17x350
def rule := Lift.literal 243 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 178, 182, 183, 184, 185, 186, 187, 192, 193, 195, 196, 200, 201, 203, 204, 209, 210, 214, 216, 218, 221, 224, 225, 226, 228, 233, 234, 235, 237, 238, 240, 241]
def split : Second.Split 15 := ⟨1,7,14,11,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-9),.east⟩
def schedule := 0x1001100000000100000000100000000000100200300400000100000000000100200000100200000100000100000100200300000000100200300400000000100000000100200300000000100000000100200300400000000000000000000100200300000100000100000000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 244 schedule :=
  Lift.checked (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 178, 182, 183, 184, 185, 186, 187, 192, 193, 195, 196, 200, 201, 203, 204, 209, 210, 214, 216, 218, 221, 224, 225, 226, 228, 233, 234, 235, 237, 238, 240, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=243) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 178, 182, 183, 184, 185, 186, 187, 192, 193, 195, 196, 200, 201, 203, 204, 209, 210, 214, 216, 218, 221, 224, 225, 226, 228, 233, 234, 235, 237, 238, 240, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 244 schedule 17118 (start 26) gridRef17x350 := runRef17x350

theorem grid : Lift.gate 244 23 26 frame split 105162
    (Carrier.stop 244 schedule gridRef17x350) = true := by decide +kernel

theorem entered : Lift.Entry rule 105162 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-20,44,43⟩ 243 26 105162
    (Carrier.stop 244 schedule gridRef17x350) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 105162 ≤ 243 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 105162 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 178, 182, 183, 184, 185, 186, 187, 192, 193, 195, 196, 200, 201, 203, 204, 209, 210, 214, 216, 218, 221, 224, 225, 226, 228, 233, 234, 235, 237, 238, 240, 241]

theorem transferred : RawEntry witness split 105162 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 105162 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 105162 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=105162) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (105162+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=105162) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 243 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 105162 frame ∧
      Highway (fun i => orbit v (105162+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=243) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x350
