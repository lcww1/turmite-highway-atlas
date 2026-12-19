import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x080 229 0x1000000000100200000100000100200000100200000100200000000100200300400500000000100200000100000000000100000000100200000000100200300400500600000100200000100000100200300400500600700800900a00b00000100000100200300000000000100000100000100000000100200000100200300400500000100200000000000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 33 "" 16384 7942
#last_grid gridRef17x080 runRef17x080

namespace Ref17x080
def rule := Lift.literal 228 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 159, 160, 164, 166, 178, 180, 183, 190, 191, 194, 195, 197, 198, 199, 201, 204, 205, 211, 212, 215, 218, 221, 223, 226, 227]
def split : Second.Split 15 := ⟨12,8,15,0,5,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-17,-8),.south⟩
def schedule := 0x1000000000100200000100000100200000100200000100200000000100200300400500000000100200000100000000000100000000100200000000100200300400500600000100200000100000100200300400500600700800900a00b00000100000100200300000000000100000100000100000000100200000100200300400500000100200000000000000100000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 229 schedule :=
  Lift.checked (k:=228) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 159, 160, 164, 166, 178, 180, 183, 190, 191, 194, 195, 197, 198, 199, 201, 204, 205, 211, 212, 215, 218, 221, 223, 226, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=228) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 159, 160, 164, 166, 178, 180, 183, 190, 191, 194, 195, 197, 198, 199, 201, 204, 205, 211, 212, 215, 218, 221, 223, 226, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 229 schedule 7942 (start 33) gridRef17x080 := runRef17x080

theorem grid : Lift.gate 229 20 33 frame split 70057
    (Carrier.stop 229 schedule gridRef17x080) = true := by decide +kernel

theorem entered : Lift.Entry rule 70057 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-16,44,39⟩ 228 33 70057
    (Carrier.stop 229 schedule gridRef17x080) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 70057 ≤ 228 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 70057 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [15, 32, 49, 66, 83, 99, 100, 103, 105, 107, 108, 110, 111, 114, 115, 116, 118, 119, 120, 121, 122, 123, 124, 126, 127, 128, 133, 134, 136, 137, 138, 139, 142, 148, 151, 152, 154, 156, 158, 159, 160, 164, 166, 178, 180, 183, 190, 191, 194, 195, 197, 198, 199, 201, 204, 205, 211, 212, 215, 218, 221, 223, 226, 227]

theorem transferred : RawEntry witness split 70057 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 70057 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 70057 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=70057) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (70057+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=70057) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 228 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 70057 frame ∧
      Highway (fun i => orbit v (70057+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=228) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x080
