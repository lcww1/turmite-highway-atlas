import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x666 265 0xd00e00f01000000000000000100000100000000000100000000100000100200300000100200300400000100200000100000000100200000000000000100000000000000000100000100000000100200300400500000100000000100000100000100000100200000100200300000100200000100200000000100200000000000100200300400500600700800000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 22 "" 16384 20001
#last_grid gridRef14x666 runRef14x666

namespace Ref14x666
def rule := Lift.literal 264 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 180, 181, 182, 185, 186, 189, 192, 196, 199, 201, 203, 205, 206, 208, 214, 215, 217, 219, 220, 221, 222, 223, 225, 226, 227, 228, 231, 232, 234, 237, 242, 246, 248, 249, 251, 252, 253, 255, 257, 258, 259, 260]
def split : Second.Split 12 := ⟨5,3,9,4,7,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,13),.west⟩
def schedule := 0xd00e00f01000000000000000100000100000000000100000000100000100200300000100200300400000100200000100000000100200000000000000100000000000000000100000100000000100200300400500000100000000100000100000100000100200000100200300000100200000100200000000100200000000000100200300400500600700800000100200300000100000100200300000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100000100000100000100200000000100200000000100200300000000100200300000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 265 schedule :=
  Lift.checked (k:=264) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 180, 181, 182, 185, 186, 189, 192, 196, 199, 201, 203, 205, 206, 208, 214, 215, 217, 219, 220, 221, 222, 223, 225, 226, 227, 228, 231, 232, 234, 237, 242, 246, 248, 249, 251, 252, 253, 255, 257, 258, 259, 260]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=264) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 180, 181, 182, 185, 186, 189, 192, 196, 199, 201, 203, 205, 206, 208, 214, 215, 217, 219, 220, 221, 222, 223, 225, 226, 227, 228, 231, 232, 234, 237, 242, 246, 248, 249, 251, 252, 253, 255, 257, 258, 259, 260]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 265 schedule 20001 (start 22) gridRef14x666 := runRef14x666

theorem grid : Lift.gate 265 26 22 frame split 164838
    (Carrier.stop 265 schedule gridRef14x666) = true := by decide +kernel

theorem entered : Lift.Entry rule 164838 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-28,59,56⟩ 264 22 164838
    (Carrier.stop 265 schedule gridRef14x666) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 164838 ≤ 264 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 164838 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 260 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 90, 91, 95, 96, 99, 100, 103, 105, 107, 109, 123, 136, 149, 161, 165, 167, 171, 180, 181, 182, 185, 186, 189, 192, 196, 199, 201, 203, 205, 206, 208, 214, 215, 217, 219, 220, 221, 222, 223, 225, 226, 227, 228, 231, 232, 234, 237, 242, 246, 248, 249, 251, 252, 253, 255, 257, 258, 259, 260]

theorem transferred : RawEntry witness split 164838 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 164838 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 164838 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=164838) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (164838+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=164838) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 264 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 164838 frame ∧
      Highway (fun i => orbit v (164838+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=264) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x666
