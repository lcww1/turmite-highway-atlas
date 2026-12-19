import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x606 226 0x1001100000100000000100200300400000100000000000100000000100000000100000000000000000000100000100200000100000100000000000000100200000100200300000100200000100000000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 26 "" 16384 14342
#last_grid gridRef17x606 runRef17x606

namespace Ref17x606
def rule := Lift.literal 225 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 179, 183, 186, 187, 188, 189, 191, 193, 196, 198, 199, 200, 201, 202, 203, 205, 206, 208, 209, 211, 212, 213, 215, 220, 221, 223]
def split : Second.Split 15 := ⟨2,9,14,10,4,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-9),.east⟩
def schedule := 0x1001100000100000000100200300400000100000000000100000000100000000100000000000000000000100000100200000100000100000000000000100200000100200300000100200000100000000100000000100000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 179, 183, 186, 187, 188, 189, 191, 193, 196, 198, 199, 200, 201, 202, 203, 205, 206, 208, 209, 211, 212, 213, 215, 220, 221, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=225) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 179, 183, 186, 187, 188, 189, 191, 193, 196, 198, 199, 200, 201, 202, 203, 205, 206, 208, 209, 211, 212, 213, 215, 220, 221, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 14342 (start 26) gridRef17x606 := runRef17x606

theorem grid : Lift.gate 226 23 26 frame split 94426
    (Carrier.stop 226 schedule gridRef17x606) = true := by decide +kernel

theorem entered : Lift.Entry rule 94426 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-20,44,41⟩ 225 26 94426
    (Carrier.stop 226 schedule gridRef17x606) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 94426 ≤ 225 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 94426 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 223 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 170, 171, 173, 174, 176, 179, 183, 186, 187, 188, 189, 191, 193, 196, 198, 199, 200, 201, 202, 203, 205, 206, 208, 209, 211, 212, 213, 215, 220, 221, 223]

theorem transferred : RawEntry witness split 94426 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 94426 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 94426 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=94426) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (94426+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=94426) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 225 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 94426 frame ∧
      Highway (fun i => orbit v (94426+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=225) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x606
