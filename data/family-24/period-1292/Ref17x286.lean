import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x286 224 0x1001100000100000100200000000100200300000100200300400500600700000100000000100000100000100000100200000100200000000100000100000000000000100200000100200000000000000100200000100000100200000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 12052
#last_grid gridRef17x286 runRef17x286

namespace Ref17x286
def rule := Lift.literal 223 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 194, 196, 198, 200, 201, 203, 211, 215, 216, 219, 221]
def split : Second.Split 15 := ⟨1,3,14,11,10,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-9),.east⟩
def schedule := 0x1001100000100000100200000000100200300000100200300400500600700000100000000100000100000100000100200000100200000000100000100000000000000100200000100200000000000000100200000100000100200000100000000000000000000100000100200000000100000000000100000100000100000000000100000100200000100200000000100000000000100000000100000000100000100000000000000100000100200000000100200000000000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 194, 196, 198, 200, 201, 203, 211, 215, 216, 219, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=223) (rs:=[15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 194, 196, 198, 200, 201, 203, 211, 215, 216, 219, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 12052 (start 25) gridRef17x286 := runRef17x286

theorem grid : Lift.gate 224 22 25 frame split 81910
    (Carrier.stop 224 schedule gridRef17x286) = true := by decide +kernel

theorem entered : Lift.Entry rule 81910 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-19,44,39⟩ 223 25 81910
    (Carrier.stop 224 schedule gridRef17x286) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 81910 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 81910 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [15, 32, 49, 66, 83, 99, 101, 102, 103, 106, 107, 110, 112, 113, 114, 115, 117, 119, 120, 122, 123, 125, 126, 127, 129, 130, 133, 136, 138, 139, 140, 142, 144, 146, 147, 148, 150, 151, 154, 156, 157, 158, 159, 160, 161, 163, 166, 168, 171, 172, 173, 174, 177, 180, 181, 182, 183, 185, 187, 188, 191, 194, 196, 198, 200, 201, 203, 211, 215, 216, 219, 221]

theorem transferred : RawEntry witness split 81910 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 81910 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 81910 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=81910) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (81910+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=81910) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 81910 frame ∧
      Highway (fun i => orbit v (81910+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x286
