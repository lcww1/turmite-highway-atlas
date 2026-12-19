import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x219 237 0x1000000000100200000100200300000100200300000100200300000000100200000000100000000100200000100000000000100200300400000000000000000000000000000100000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 5146
#last_grid gridRef17x219 runRef17x219

namespace Ref17x219
def rule := Lift.literal 236 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 191, 192, 193, 194, 195, 196, 197, 198, 199, 204, 205, 206, 208, 211, 212, 214, 215, 218, 219, 223, 227, 231, 234, 235]
def split : Second.Split 15 := ⟨0,13,11,12,0,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(7,-19),.east⟩
def schedule := 0x1000000000100200000100200300000100200300000100200300000000100200000000100000000100200000100000000000100200300400000000000000000000000000000100000100000100000000100000100000100200300400000100000100200000000100200000100200000000100200300400500600700800900000000100200300000000100000100000100000100200000000100200000000000100200000100200300000100200000100000100000000100000100000100200000000100200300000100200300400500600700800900a00b00c00d00e00f01001101201301400000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 191, 192, 193, 194, 195, 196, 197, 198, 199, 204, 205, 206, 208, 211, 212, 214, 215, 218, 219, 223, 227, 231, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=236) (rs:=[15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 191, 192, 193, 194, 195, 196, 197, 198, 199, 204, 205, 206, 208, 211, 212, 214, 215, 218, 219, 223, 227, 231, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 5146 (start 23) gridRef17x219 := runRef17x219

theorem grid : Lift.gate 237 15 23 frame split 61754
    (Carrier.stop 237 schedule gridRef17x219) = true := by decide +kernel

theorem entered : Lift.Entry rule 61754 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-22,37,41⟩ 236 23 61754
    (Carrier.stop 237 schedule gridRef17x219) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61754 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61754 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [15, 32, 49, 66, 83, 104, 108, 109, 112, 114, 116, 117, 119, 121, 124, 128, 131, 132, 133, 136, 137, 140, 142, 144, 146, 147, 151, 152, 162, 163, 166, 169, 170, 173, 175, 180, 182, 184, 185, 187, 189, 191, 192, 193, 194, 195, 196, 197, 198, 199, 204, 205, 206, 208, 211, 212, 214, 215, 218, 219, 223, 227, 231, 234, 235]

theorem transferred : RawEntry witness split 61754 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61754 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61754 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=61754) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61754+i)) 1292 (2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=61754) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61754 frame ∧
      Highway (fun i => orbit v (61754+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x219
