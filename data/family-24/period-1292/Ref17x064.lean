import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x064 192 0x1001100000100200300400500000100200000100000100200300400500600700800900a00b00000100000100200300000000000100000100000100000000100200000100200300400500000100200000000000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 28 "" 16384 4751
#last_grid gridRef17x064 runRef17x064

namespace Ref17x064
def rule := Lift.literal 191 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 159, 160, 164, 166, 178, 180, 183, 189]
def split : Second.Split 15 := ⟨0,4,0,12,9,15,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-7),.south⟩
def schedule := 0x1001100000100200300400500000100200000100000100200300400500600700800900a00b00000100000100200300000000000100000100000100000000100200000100200300400500000100200000000000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 192 schedule :=
  Lift.checked (k:=191) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 159, 160, 164, 166, 178, 180, 183, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=191) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 159, 160, 164, 166, 178, 180, 183, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 192 schedule 4751 (start 28) gridRef17x064 := runRef17x064

theorem grid : Lift.gate 192 20 28 frame split 44231
    (Carrier.stop 192 schedule gridRef17x064) = true := by decide +kernel

theorem entered : Lift.Entry rule 44231 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-15,39,31⟩ 191 28 44231
    (Carrier.stop 192 schedule gridRef17x064) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44231 ≤ 191 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44231 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 159, 160, 164, 166, 178, 180, 183, 189]

theorem transferred : RawEntry witness split 44231 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44231 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44231 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=44231) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44231+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=44231) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 191 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44231 frame ∧
      Highway (fun i => orbit v (44231+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=191) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x064
