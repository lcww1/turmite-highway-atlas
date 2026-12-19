import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x866 209 0x1000000100200000100000100200000100200300000100200000000100200000100200000000000000000000000100200300400500000000100000000100200000100200000100200000000000000100000100200000100000000100200000100000000100000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 17 "" 16384 5119
#last_grid gridRef17x866 runRef17x866

namespace Ref17x866
def rule := Lift.literal 208 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 184, 185, 188, 191, 192, 195, 199, 202, 204, 207]
def split : Second.Split 15 := ⟨3,12,2,9,1,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0x1000000100200000100000100200000100200300000100200000000100200000100200000000000000000000000100200300400500000000100000000100200000100200000100200000000000000100000100200000100000000100200000100000000100000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 209 schedule :=
  Lift.checked (k:=208) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 184, 185, 188, 191, 192, 195, 199, 202, 204, 207]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=208) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 184, 185, 188, 191, 192, 195, 199, 202, 204, 207]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 209 schedule 5119 (start 17) gridRef17x866 := runRef17x866

theorem grid : Lift.gate 209 19 17 frame split 55543
    (Carrier.stop 209 schedule gridRef17x866) = true := by decide +kernel

theorem entered : Lift.Entry rule 55543 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,39,35⟩ 208 17 55543
    (Carrier.stop 209 schedule gridRef17x866) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 55543 ≤ 208 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 55543 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 207 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 143, 144, 146, 149, 150, 152, 155, 157, 158, 159, 160, 163, 166, 169, 170, 172, 173, 179, 180, 181, 182, 183, 184, 185, 188, 191, 192, 195, 199, 202, 204, 207]

theorem transferred : RawEntry witness split 55543 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 55543 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 55543 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=55543) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (55543+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=55543) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 208 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 55543 frame ∧
      Highway (fun i => orbit v (55543+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=208) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x866
