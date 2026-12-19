import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x189 213 0xe00000000000100000100000000100200300400500600700000000000100000000100200300400000100200000100000100000100200000000100200000000000000000000000000100000100200300400000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 7346
#last_grid gridRef15x189 runRef15x189

namespace Ref15x189
def rule := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 163, 165, 166, 167, 168, 169, 170, 171, 172, 175, 176, 179, 181, 183, 186, 191, 192, 194, 195, 196, 204, 205, 207, 209, 210, 211]
def split : Second.Split 13 := ⟨9,10,6,1,1,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00000000000100000100000000100200300400500600700000000000100000000100200300400000100200000100000100000100200000000100200000000000000000000000000100000100200300400000100200300000100200000100200300400500000000100000000100000000000100200300400000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 163, 165, 166, 167, 168, 169, 170, 171, 172, 175, 176, 179, 181, 183, 186, 191, 192, 194, 195, 196, 204, 205, 207, 209, 210, 211]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=212) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 163, 165, 166, 167, 168, 169, 170, 171, 172, 175, 176, 179, 181, 183, 186, 191, 192, 194, 195, 196, 204, 205, 207, 209, 210, 211]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 7346 (start 21) gridRef15x189 := runRef15x189

theorem grid : Lift.gate 213 13 21 frame split 52029
    (Carrier.stop 213 schedule gridRef15x189) = true := by decide +kernel

theorem entered : Lift.Entry rule 52029 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-13,35,33⟩ 212 21 52029
    (Carrier.stop 213 schedule gridRef15x189) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 52029 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 52029 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 211 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 137, 138, 139, 141, 142, 144, 145, 151, 154, 158, 163, 165, 166, 167, 168, 169, 170, 171, 172, 175, 176, 179, 181, 183, 186, 191, 192, 194, 195, 196, 204, 205, 207, 209, 210, 211]

theorem transferred : RawEntry witness split 52029 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 52029 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 52029 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52029) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (52029+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=52029) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 52029 frame ∧
      Highway (fun i => orbit v (52029+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x189
