import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x483 230 0xd00e00f00000100000000000000000100000000100200000000000100000000100200000100000000100200000000100200000000000000100200300000000100000100200300000000100200300000000100200300400500000000000100000000000100200000100200300000100200000000100000000000000000000000000100000000100000100000100000100200000000000000100200000000100200000000000000000100200300400500600700000100200000000100000100000000000000100200300400500000100000000100200000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 27 "" 16384 17061
#last_grid gridRef14x483 runRef14x483

namespace Ref14x483
def rule := Lift.literal 229 [12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 176, 177, 181, 182, 186, 188, 189, 193, 194, 195, 196, 199, 200, 203, 204, 206, 209, 210, 212, 213, 214, 217, 218, 220, 221, 222, 223, 224, 226]
def split : Second.Split 12 := ⟨3,4,2,6,6,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-20,-5),.south⟩
def schedule := 0xd00e00f00000100000000000000000100000000100200000000000100000000100200000100000000100200000000100200000000000000100200300000000100000100200300000000100200300000000100200300400500000000000100000000000100200000100200300000100200000000100000000000000000000000000100000000100000100000100000100200000000000000100200000000100200000000000000000100200300400500600700000100200000000100000100000000000000100200300400500000100000000100200000100000100000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 176, 177, 181, 182, 186, 188, 189, 193, 194, 195, 196, 199, 200, 203, 204, 206, 209, 210, 212, 213, 214, 217, 218, 220, 221, 222, 223, 224, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=229) (rs:=[12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 176, 177, 181, 182, 186, 188, 189, 193, 194, 195, 196, 199, 200, 203, 204, 206, 209, 210, 212, 213, 214, 217, 218, 220, 221, 222, 223, 224, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 17061 (start 27) gridRef14x483 := runRef14x483

theorem grid : Lift.gate 230 22 27 frame split 105775
    (Carrier.stop 230 schedule gridRef14x483) = true := by decide +kernel

theorem entered : Lift.Entry rule 105775 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-15,52,45⟩ 229 27 105775
    (Carrier.stop 230 schedule gridRef14x483) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 105775 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 105775 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [12, 26, 40, 54, 68, 81, 83, 85, 87, 90, 91, 93, 99, 100, 101, 102, 104, 106, 107, 110, 118, 119, 120, 121, 122, 125, 126, 129, 130, 131, 132, 135, 137, 139, 141, 142, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 157, 161, 164, 165, 166, 168, 169, 170, 176, 177, 181, 182, 186, 188, 189, 193, 194, 195, 196, 199, 200, 203, 204, 206, 209, 210, 212, 213, 214, 217, 218, 220, 221, 222, 223, 224, 226]

theorem transferred : RawEntry witness split 105775 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 105775 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 105775 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=105775) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (105775+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=105775) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 105775 frame ∧
      Highway (fun i => orbit v (105775+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x483
