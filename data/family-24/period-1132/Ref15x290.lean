import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x290 239 0xe00f00000100200300000000000000000000000000100000100200300400500000100200000000000000100000000000100000100200000000100200300000100200300400500000000100000000100000100000000000000100200300000100200300000100200000100000100200300400000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 10074
#last_grid gridRef15x290 runRef15x290

namespace Ref15x290
def rule := Lift.literal 238 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 167, 169, 172, 176, 180, 181, 182, 183, 185, 187, 188, 190, 191, 197, 201, 202, 205, 207, 208, 209, 211, 212, 213, 214, 217, 223, 225, 226, 227, 228, 229, 230, 231, 232, 236]
def split : Second.Split 13 := ⟨9,3,3,1,8,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00f00000100200300000000000000000000000000100000100200300400500000100200000000000000100000000000100000100200000000100200300000100200300400500000000100000000100000100000000000000100200300000100200300000100200000100000100200300400000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 167, 169, 172, 176, 180, 181, 182, 183, 185, 187, 188, 190, 191, 197, 201, 202, 205, 207, 208, 209, 211, 212, 213, 214, 217, 223, 225, 226, 227, 228, 229, 230, 231, 232, 236]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 167, 169, 172, 176, 180, 181, 182, 183, 185, 187, 188, 190, 191, 197, 201, 202, 205, 207, 208, 209, 211, 212, 213, 214, 217, 223, 225, 226, 227, 228, 229, 230, 231, 232, 236]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 10074 (start 21) gridRef15x290 := runRef15x290

theorem grid : Lift.gate 239 14 21 frame split 74061
    (Carrier.stop 239 schedule gridRef15x290) = true := by decide +kernel

theorem entered : Lift.Entry rule 74061 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-14,37,39⟩ 238 21 74061
    (Carrier.stop 239 schedule gridRef15x290) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 74061 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 74061 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 167, 169, 172, 176, 180, 181, 182, 183, 185, 187, 188, 190, 191, 197, 201, 202, 205, 207, 208, 209, 211, 212, 213, 214, 217, 223, 225, 226, 227, 228, 229, 230, 231, 232, 236]

theorem transferred : RawEntry witness split 74061 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 74061 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 74061 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74061) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (74061+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=74061) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 74061 frame ∧
      Highway (fun i => orbit v (74061+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x290
