import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x375 229 0xf01001100000100200000000100000100000000100000100000000000000000100000000000000100000000100000000000100200300000100000100200000000100200000100200000000100200300000100200300400500600000000100000100200000100200300400500000000100000100000000100000100200000100200000000100000000000100000000000100200300400500000000100000100200300000000100000100200300000000100200000100200000100000000000100000100200000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 25 "" 16384 16723
#last_grid gridRef16x375 runRef16x375

namespace Ref16x375
def rule := Lift.literal 228 [14, 30, 46, 62, 78, 94, 95, 96, 97, 100, 102, 103, 104, 106, 109, 112, 113, 117, 119, 120, 124, 126, 127, 133, 134, 135, 137, 138, 139, 141, 142, 145, 148, 150, 151, 153, 155, 156, 162, 165, 167, 168, 175, 179, 180, 183, 186, 187, 190, 192, 196, 197, 198, 200, 201, 203, 204, 205, 206, 208, 209, 210, 211, 212, 214, 216, 217, 219, 221, 222, 225]
def split : Second.Split 14 := ⟨10,0,14,1,12,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,28),.north⟩
def schedule := 0xf01001100000100200000000100000100000000100000100000000000000000100000000000000100000000100000000000100200300000100000100200000000100200000100200000000100200300000100200300400500600000000100000100200000100200300400500000000100000100000000100000100200000100200000000100000000000100000000000100200300400500000000100000100200300000000100000100200300000000100200000100200000100000000000100000100200000000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 100, 102, 103, 104, 106, 109, 112, 113, 117, 119, 120, 124, 126, 127, 133, 134, 135, 137, 138, 139, 141, 142, 145, 148, 150, 151, 153, 155, 156, 162, 165, 167, 168, 175, 179, 180, 183, 186, 187, 190, 192, 196, 197, 198, 200, 201, 203, 204, 205, 206, 208, 209, 210, 211, 212, 214, 216, 217, 219, 221, 222, 225]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=228) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 97, 100, 102, 103, 104, 106, 109, 112, 113, 117, 119, 120, 124, 126, 127, 133, 134, 135, 137, 138, 139, 141, 142, 145, 148, 150, 151, 153, 155, 156, 162, 165, 167, 168, 175, 179, 180, 183, 186, 187, 190, 192, 196, 197, 198, 200, 201, 203, 204, 205, 206, 208, 209, 210, 211, 212, 214, 216, 217, 219, 221, 222, 225]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 16723 (start 25) gridRef16x375 := runRef16x375

theorem grid : Lift.gate 229 22 25 frame split 133681
    (Carrier.stop 229 schedule gridRef16x375) = true := by decide +kernel

theorem entered : Lift.Entry rule 133681 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-25,47,64⟩ 228 25 133681
    (Carrier.stop 229 schedule gridRef16x375) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 133681 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 133681 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 225 [14, 30, 46, 62, 78, 94, 95, 96, 97, 100, 102, 103, 104, 106, 109, 112, 113, 117, 119, 120, 124, 126, 127, 133, 134, 135, 137, 138, 139, 141, 142, 145, 148, 150, 151, 153, 155, 156, 162, 165, 167, 168, 175, 179, 180, 183, 186, 187, 190, 192, 196, 197, 198, 200, 201, 203, 204, 205, 206, 208, 209, 210, 211, 212, 214, 216, 217, 219, 221, 222, 225]

theorem transferred : RawEntry witness split 133681 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 133681 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 133681 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=133681) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (133681+i)) 1212 (2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=133681) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 133681 frame ∧
      Highway (fun i => orbit v (133681+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x375
