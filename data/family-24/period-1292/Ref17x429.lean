import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x429 203 0x1001101200000000000000000000100000100000000000000000100200000100000000000000100200000100000100200000100000000000100000100200000100000000100000000000000100200300400500000100000000000000100200000000000100000100000100200000000100200000000100000000000100000100000100000000000000000100000000000100000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 27 "" 16384 15505
#last_grid gridRef17x429 runRef17x429

namespace Ref17x429
def rule := Lift.literal 202 [15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 183, 186, 187, 188, 189, 190, 192, 194, 195, 196, 197, 198, 199]
def split : Second.Split 15 := ⟨1,12,13,11,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,-23),.south⟩
def schedule := 0x1001101200000000000000000000100000100000000000000000100200000100000000000000100200000100000100200000100000000000100000100200000100000000100000000000000100200300400500000100000000000000100200000000000100000100000100200000000100200000000100000000000100000100000100000000000000000100000000000100000100200300000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 183, 186, 187, 188, 189, 190, 192, 194, 195, 196, 197, 198, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=202) (rs:=[15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 183, 186, 187, 188, 189, 190, 192, 194, 195, 196, 197, 198, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 15505 (start 27) gridRef17x429 := runRef17x429

theorem grid : Lift.gate 203 16 27 frame split 123915
    (Carrier.stop 203 schedule gridRef17x429) = true := by decide +kernel

theorem entered : Lift.Entry rule 123915 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-27,49,49⟩ 202 27 123915
    (Carrier.stop 203 schedule gridRef17x429) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 123915 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 123915 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [15, 32, 49, 66, 83, 99, 101, 105, 107, 108, 109, 111, 112, 113, 114, 115, 117, 119, 121, 122, 123, 125, 126, 129, 130, 133, 135, 137, 138, 139, 142, 143, 144, 145, 147, 153, 154, 155, 156, 158, 159, 161, 164, 166, 167, 168, 170, 173, 175, 178, 179, 180, 181, 183, 186, 187, 188, 189, 190, 192, 194, 195, 196, 197, 198, 199]

theorem transferred : RawEntry witness split 123915 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 123915 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 123915 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=123915) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (123915+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=123915) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 123915 frame ∧
      Highway (fun i => orbit v (123915+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x429
