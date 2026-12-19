import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x276 233 0xd00e00f01001101201301400000000000100200000100200300400500000100200000000100000100000000100200300000000000000000000100000000100000000100200300000100000000000000000100000100000000000000100200000000100000000000100000000000000100000100200000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 14 "" 16384 8052
#last_grid gridRef14x276 runRef14x276

namespace Ref14x276
def rule := Lift.literal 232 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 182, 183, 185, 189, 190, 192, 193, 195, 196, 197, 198, 199, 200, 204, 205, 207, 209, 210, 213, 219, 222, 223, 224]
def split : Second.Split 12 := ⟨1,10,3,8,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xd00e00f01001101201301400000000000100200000100200300400500000100200000000100000100000000100200300000000000000000000100000000100000000100200300000100000000000000000100000100000000000000100200000000100000000000100000000000000100000100200000100000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 233 schedule :=
  Lift.checked (k:=232) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 182, 183, 185, 189, 190, 192, 193, 195, 196, 197, 198, 199, 200, 204, 205, 207, 209, 210, 213, 219, 222, 223, 224]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=232) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 182, 183, 185, 189, 190, 192, 193, 195, 196, 197, 198, 199, 200, 204, 205, 207, 209, 210, 213, 219, 222, 223, 224]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 233 schedule 8052 (start 14) gridRef14x276 := runRef14x276

theorem grid : Lift.gate 233 13 14 frame split 54485
    (Carrier.stop 233 schedule gridRef14x276) = true := by decide +kernel

theorem entered : Lift.Entry rule 54485 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-21,33,36⟩ 232 14 54485
    (Carrier.stop 233 schedule gridRef14x276) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 54485 ≤ 232 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 54485 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 224 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 154, 157, 159, 160, 161, 162, 164, 165, 166, 168, 169, 172, 173, 174, 175, 177, 179, 180, 181, 182, 183, 185, 189, 190, 192, 193, 195, 196, 197, 198, 199, 200, 204, 205, 207, 209, 210, 213, 219, 222, 223, 224]

theorem transferred : RawEntry witness split 54485 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 54485 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 54485 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=54485) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (54485+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=54485) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 232 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 54485 frame ∧
      Highway (fun i => orbit v (54485+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=232) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x276
