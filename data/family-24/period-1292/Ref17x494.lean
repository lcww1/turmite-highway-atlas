import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x494 232 0x1000000100000000000000000100000100200300000000000000000000100000100000000000100000000100000000100000000100000100000100200300400500600000100200000100200300000000100000000100000000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 13946
#last_grid gridRef17x494 runRef17x494

namespace Ref17x494
def rule := Lift.literal 231 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 177, 179, 180, 184, 187, 194, 196, 198, 199, 201, 202, 204, 205, 207, 208, 209, 211, 213, 214, 215, 216, 217, 218, 222, 224, 225, 226, 227, 228, 230]
def split : Second.Split 15 := ⟨2,2,14,10,11,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-9),.east⟩
def schedule := 0x1000000100000000000000000100000100200300000000000000000000100000100000000000100000000100000000100000000100000100000100200300400500600000100200000100200300000000100000000100000000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 232 schedule :=
  Lift.checked (k:=231) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 177, 179, 180, 184, 187, 194, 196, 198, 199, 201, 202, 204, 205, 207, 208, 209, 211, 213, 214, 215, 216, 217, 218, 222, 224, 225, 226, 227, 228, 230]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=231) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 177, 179, 180, 184, 187, 194, 196, 198, 199, 201, 202, 204, 205, 207, 208, 209, 211, 213, 214, 215, 216, 217, 218, 222, 224, 225, 226, 227, 228, 230]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 232 schedule 13946 (start 23) gridRef17x494 := runRef17x494

theorem grid : Lift.gate 232 18 23 frame split 82310
    (Carrier.stop 232 schedule gridRef17x494) = true := by decide +kernel

theorem entered : Lift.Entry rule 82310 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-15,41,36⟩ 231 23 82310
    (Carrier.stop 232 schedule gridRef17x494) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82310 ≤ 231 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82310 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 230 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 177, 179, 180, 184, 187, 194, 196, 198, 199, 201, 202, 204, 205, 207, 208, 209, 211, 213, 214, 215, 216, 217, 218, 222, 224, 225, 226, 227, 228, 230]

theorem transferred : RawEntry witness split 82310 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82310 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82310 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=82310) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82310+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=82310) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 231 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 82310 frame ∧
      Highway (fun i => orbit v (82310+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=231) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x494
