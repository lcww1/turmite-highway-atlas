import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x067 236 0xd00e00f01000000000100000000100000000000000100200300400500000100000000000100000100000100000100000100200300000100200300000100200000100200300000000100000100200300400500000100200300400500000000100200000000000100000000000100200000100200300000100200000000100000000000000000000000000100000000100000100000100000100200000000000000100200000000100200000000000000000100200300400500600700000100200000000100000100000000000000100200300400500000100000000100200000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 29 "" 16384 15629
#last_grid gridRef14x067 runRef14x067

namespace Ref14x067
def rule := Lift.literal 235 [12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 174, 180, 186, 188, 189, 193, 196, 200, 204, 206, 208, 210, 212, 213, 214, 216, 222, 223, 224, 225, 227, 228, 230, 231]
def split : Second.Split 12 := ⟨0,5,2,9,5,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,-7),.south⟩
def schedule := 0xd00e00f01000000000100000000100000000000000100200300400500000100000000000100000100000100000100000100200300000100200300000100200000100200300000000100000100200300400500000100200300400500000000100200000000000100000000000100200000100200300000100200000000100000000000000000000000000100000000100000100000100000100200000000000000100200000000100200000000000000000100200300400500600700000100200000000100000100000000000000100200300400500000100000000100200000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 236 schedule :=
  Lift.checked (k:=235) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 174, 180, 186, 188, 189, 193, 196, 200, 204, 206, 208, 210, 212, 213, 214, 216, 222, 223, 224, 225, 227, 228, 230, 231]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=235) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 174, 180, 186, 188, 189, 193, 196, 200, 204, 206, 208, 210, 212, 213, 214, 216, 222, 223, 224, 225, 227, 228, 230, 231]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 236 schedule 15629 (start 29) gridRef14x067 := runRef14x067

theorem grid : Lift.gate 236 17 29 frame split 102523
    (Carrier.stop 236 schedule gridRef14x067) = true := by decide +kernel

theorem entered : Lift.Entry rule 102523 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-12,53,44⟩ 235 29 102523
    (Carrier.stop 236 schedule gridRef14x067) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 102523 ≤ 235 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 102523 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 231 [12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 174, 180, 186, 188, 189, 193, 196, 200, 204, 206, 208, 210, 212, 213, 214, 216, 222, 223, 224, 225, 227, 228, 230, 231]

theorem transferred : RawEntry witness split 102523 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 102523 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 102523 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=102523) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (102523+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=102523) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 235 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 102523 frame ∧
      Highway (fun i => orbit v (102523+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=235) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x067
