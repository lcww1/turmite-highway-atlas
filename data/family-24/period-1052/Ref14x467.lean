import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x467 219 0xd00000100000000000100000000100000100000000000100000100200000100000000000000000000100000000100200300000000000100000000000100200300000100200000100000000100200000000100200000100200300000000100200000000000100000000000000000000000000100200000000100000000100000100200000100000000100200000100000100000000100000100000000000100200300400000100000100000000100000100200000000000000100000000000000100000000000000000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 14233
#last_grid gridRef14x467 runRef14x467

namespace Ref14x467
def rule := Lift.literal 218 [12, 26, 40, 54, 68, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 102, 104, 105, 107, 109, 114, 115, 116, 118, 120, 121, 123, 125, 128, 129, 131, 134, 136, 137, 139, 140, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 157, 158, 162, 165, 166, 169, 170, 172, 175, 179, 180, 181, 183, 184, 185, 189, 190, 192, 193, 194, 195, 196, 197, 199, 202, 204, 205, 206, 208, 210, 211, 213, 214, 215, 217]
def split : Second.Split 12 := ⟨3,2,12,6,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,14),.east⟩
def schedule := 0xd00000100000000000100000000100000100000000000100000100200000100000000000000000000100000000100200300000000000100000000000100200300000100200000100000000100200000000100200000100200300000000100200000000000100000000000000000000000000100200000000100000000100000100200000100000000100200000100000100000000100000100000000000100200300400000100000100000000100000100200000000000000100000000000000100000000000000000000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[12, 26, 40, 54, 68, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 102, 104, 105, 107, 109, 114, 115, 116, 118, 120, 121, 123, 125, 128, 129, 131, 134, 136, 137, 139, 140, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 157, 158, 162, 165, 166, 169, 170, 172, 175, 179, 180, 181, 183, 184, 185, 189, 190, 192, 193, 194, 195, 196, 197, 199, 202, 204, 205, 206, 208, 210, 211, 213, 214, 215, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=218) (rs:=[12, 26, 40, 54, 68, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 102, 104, 105, 107, 109, 114, 115, 116, 118, 120, 121, 123, 125, 128, 129, 131, 134, 136, 137, 139, 140, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 157, 158, 162, 165, 166, 169, 170, 172, 175, 179, 180, 181, 183, 184, 185, 189, 190, 192, 193, 194, 195, 196, 197, 199, 202, 204, 205, 206, 208, 210, 211, 213, 214, 215, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 14233 (start 23) gridRef14x467 := runRef14x467

theorem grid : Lift.gate 219 49 23 frame split 91868
    (Carrier.stop 219 schedule gridRef14x467) = true := by decide +kernel

theorem entered : Lift.Entry rule 91868 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-23,45,54⟩ 218 23 91868
    (Carrier.stop 219 schedule gridRef14x467) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 91868 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 91868 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [12, 26, 40, 54, 68, 82, 84, 85, 86, 87, 88, 89, 91, 92, 93, 94, 96, 97, 98, 99, 102, 104, 105, 107, 109, 114, 115, 116, 118, 120, 121, 123, 125, 128, 129, 131, 134, 136, 137, 139, 140, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 157, 158, 162, 165, 166, 169, 170, 172, 175, 179, 180, 181, 183, 184, 185, 189, 190, 192, 193, 194, 195, 196, 197, 199, 202, 204, 205, 206, 208, 210, 211, 213, 214, 215, 217]

theorem transferred : RawEntry witness split 91868 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 91868 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 91868 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=91868) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (91868+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=91868) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 91868 frame ∧
      Highway (fun i => orbit v (91868+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x467
