import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x863 216 0x1001101201300000000100000000100000100000000100200000100200300400000000000100200000000000100000100000100200300000100200000100000100200300400000000100000000000100200300400000000000000100000000100000100200300400000000100000000000000000000100000100000000000000100000100200300400500000000000000100200300000100000100000000100000000000100200300000000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 26 "" 16384 6146
#last_grid gridRef17x863 runRef17x863

namespace Ref17x863
def rule := Lift.literal 215 [15, 32, 49, 66, 83, 99, 100, 102, 103, 107, 108, 109, 111, 112, 114, 116, 120, 121, 122, 123, 129, 131, 132, 133, 134, 136, 138, 139, 140, 141, 142, 143, 145, 146, 151, 153, 154, 156, 157, 158, 159, 164, 165, 166, 168, 169, 174, 176, 179, 183, 185, 187, 188, 189, 192, 193, 194, 199, 202, 203, 205, 207, 208, 210, 211]
def split : Second.Split 15 := ⟨3,11,15,9,2,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,8),.west⟩
def schedule := 0x1001101201300000000100000000100000100000000100200000100200300400000000000100200000000000100000100000100200300000100200000100000100200300400000000100000000000100200300400000000000000100000000100000100200300400000000100000000000000000000100000100000000000000100000100200300400500000000000000100200300000100000100000000100000000000100200300000000100000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 103, 107, 108, 109, 111, 112, 114, 116, 120, 121, 122, 123, 129, 131, 132, 133, 134, 136, 138, 139, 140, 141, 142, 143, 145, 146, 151, 153, 154, 156, 157, 158, 159, 164, 165, 166, 168, 169, 174, 176, 179, 183, 185, 187, 188, 189, 192, 193, 194, 199, 202, 203, 205, 207, 208, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=215) (rs:=[15, 32, 49, 66, 83, 99, 100, 102, 103, 107, 108, 109, 111, 112, 114, 116, 120, 121, 122, 123, 129, 131, 132, 133, 134, 136, 138, 139, 140, 141, 142, 143, 145, 146, 151, 153, 154, 156, 157, 158, 159, 164, 165, 166, 168, 169, 174, 176, 179, 183, 185, 187, 188, 189, 192, 193, 194, 199, 202, 203, 205, 207, 208, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 6146 (start 26) gridRef17x863 := runRef17x863

theorem grid : Lift.gate 216 18 26 frame split 55284
    (Carrier.stop 216 schedule gridRef17x863) = true := by decide +kernel

theorem entered : Lift.Entry rule 55284 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-15,41,30⟩ 215 26 55284
    (Carrier.stop 216 schedule gridRef17x863) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55284 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55284 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [15, 32, 49, 66, 83, 99, 100, 102, 103, 107, 108, 109, 111, 112, 114, 116, 120, 121, 122, 123, 129, 131, 132, 133, 134, 136, 138, 139, 140, 141, 142, 143, 145, 146, 151, 153, 154, 156, 157, 158, 159, 164, 165, 166, 168, 169, 174, 176, 179, 183, 185, 187, 188, 189, 192, 193, 194, 199, 202, 203, 205, 207, 208, 210, 211]

theorem transferred : RawEntry witness split 55284 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55284 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55284 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=55284) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55284+i)) 1292 (-2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=55284) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55284 frame ∧
      Highway (fun i => orbit v (55284+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x863
