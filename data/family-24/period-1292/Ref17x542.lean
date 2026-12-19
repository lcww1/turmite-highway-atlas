import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x542 217 0x1001100000100000000000100000000100000000100000100200300000100200300400500000000000100200300000000000000100200300000000000000100200000000100200300000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 28 "" 16384 12210
#last_grid gridRef17x542 runRef17x542

namespace Ref17x542
def rule := Lift.literal 216 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 172, 173, 176, 177, 178, 179, 183, 184, 185, 186, 190, 191, 192, 198, 202, 204, 205, 207, 208, 210, 211, 212, 214]
def split : Second.Split 15 := ⟨2,5,14,10,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-9),.east⟩
def schedule := 0x1001100000100000000000100000000100000000100000100200300000100200300400500000000000100200300000000000000100200300000000000000100200000000100200300000000100200300000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 172, 173, 176, 177, 178, 179, 183, 184, 185, 186, 190, 191, 192, 198, 202, 204, 205, 207, 208, 210, 211, 212, 214]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=216) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 172, 173, 176, 177, 178, 179, 183, 184, 185, 186, 190, 191, 192, 198, 202, 204, 205, 207, 208, 210, 211, 212, 214]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 12210 (start 28) gridRef17x542 := runRef17x542

theorem grid : Lift.gate 217 20 28 frame split 94434
    (Carrier.stop 217 schedule gridRef17x542) = true := by decide +kernel

theorem entered : Lift.Entry rule 94434 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-17,46,43⟩ 216 28 94434
    (Carrier.stop 217 schedule gridRef17x542) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 94434 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 94434 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 214 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 167, 168, 172, 173, 176, 177, 178, 179, 183, 184, 185, 186, 190, 191, 192, 198, 202, 204, 205, 207, 208, 210, 211, 212, 214]

theorem transferred : RawEntry witness split 94434 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 94434 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 94434 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=94434) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (94434+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=94434) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 94434 frame ∧
      Highway (fun i => orbit v (94434+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x542
