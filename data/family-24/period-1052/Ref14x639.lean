import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x639 230 0xd00e00000100000000000000000100000100000100000000000100200000000100000000100200300000100000000100000000000000000000000000100000000100200300000000100000100200000000100000000100200000000000100000000000100200000100200300000100200000000100000000000000000000000000100000000100000100000100000100200000000000000100200000000100200000000000000000100200300400500600700000100200000000100000100000000000000100200300400500000100000000100200000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 35 "" 16384 15546
#last_grid gridRef14x639 runRef14x639

namespace Ref14x639
def rule := Lift.literal 229 [12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 174, 176, 177, 180, 182, 183, 187, 188, 190, 191, 192, 193, 194, 195, 196, 197, 199, 200, 202, 206, 207, 209, 210, 213, 214, 215, 217, 219, 221, 222, 223, 224, 225, 227]
def split : Second.Split 12 := ⟨5,5,10,4,5,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-21,-6),.south⟩
def schedule := 0xd00e00000100000000000000000100000100000100000000000100200000000100000000100200300000100000000100000000000000000000000000100000000100200300000000100000100200000000100000000100200000000000100000000000100200000100200300000100200000000100000000000000000000000000100000000100000100000100000100200000000000000100200000000100200000000000000000100200300400500600700000100200000000100000100000000000000100200300400500000100000000100200000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 174, 176, 177, 180, 182, 183, 187, 188, 190, 191, 192, 193, 194, 195, 196, 197, 199, 200, 202, 206, 207, 209, 210, 213, 214, 215, 217, 219, 221, 222, 223, 224, 225, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=229) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 174, 176, 177, 180, 182, 183, 187, 188, 190, 191, 192, 193, 194, 195, 196, 197, 199, 200, 202, 206, 207, 209, 210, 213, 214, 215, 217, 219, 221, 222, 223, 224, 225, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 15546 (start 35) gridRef14x639 := runRef14x639

theorem grid : Lift.gate 230 15 35 frame split 99661
    (Carrier.stop 230 schedule gridRef14x639) = true := by decide +kernel

theorem entered : Lift.Entry rule 99661 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-31,-9,53,40⟩ 229 35 99661
    (Carrier.stop 230 schedule gridRef14x639) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 99661 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 99661 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 173, 174, 176, 177, 180, 182, 183, 187, 188, 190, 191, 192, 193, 194, 195, 196, 197, 199, 200, 202, 206, 207, 209, 210, 213, 214, 215, 217, 219, 221, 222, 223, 224, 225, 227]

theorem transferred : RawEntry witness split 99661 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 99661 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 99661 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=99661) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (99661+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=99661) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 99661 frame ∧
      Highway (fun i => orbit v (99661+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x639
