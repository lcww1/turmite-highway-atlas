import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x015 219 0xd00e00f01001101200000000000100000000100200000000000000100200000000000100000100000100000100000000100000000000100200000100000000100000000100000000000000000100000100000100200300400500000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 15745
#last_grid gridRef14x015 runRef14x015

namespace Ref14x015
def rule := Lift.literal 218 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 164, 166, 168, 169, 170, 171, 172, 174, 175, 177, 178, 180, 183, 184, 185, 187, 188, 190, 192, 194, 196, 197, 198, 201, 202, 203, 204, 207, 208, 210, 211, 212]
def split : Second.Split 12 := ⟨0,1,2,9,9,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-18,-19),.south⟩
def schedule := 0xd00e00f01001101200000000000100000000100200000000000000100200000000000100000100000100000100000000100000000000100200000100000000100000000100000000000000000100000100000100200300400500000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 164, 166, 168, 169, 170, 171, 172, 174, 175, 177, 178, 180, 183, 184, 185, 187, 188, 190, 192, 194, 196, 197, 198, 201, 202, 203, 204, 207, 208, 210, 211, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=218) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 164, 166, 168, 169, 170, 171, 172, 174, 175, 177, 178, 180, 183, 184, 185, 187, 188, 190, 192, 194, 196, 197, 198, 201, 202, 203, 204, 207, 208, 210, 211, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 15745 (start 26) gridRef14x015 := runRef14x015

theorem grid : Lift.gate 219 15 26 frame split 117943
    (Carrier.stop 219 schedule gridRef14x015) = true := by decide +kernel

theorem entered : Lift.Entry rule 117943 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-22,58,48⟩ 218 26 117943
    (Carrier.stop 219 schedule gridRef14x015) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 117943 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 117943 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 164, 166, 168, 169, 170, 171, 172, 174, 175, 177, 178, 180, 183, 184, 185, 187, 188, 190, 192, 194, 196, 197, 198, 201, 202, 203, 204, 207, 208, 210, 211, 212]

theorem transferred : RawEntry witness split 117943 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 117943 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 117943 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=117943) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (117943+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=117943) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 117943 frame ∧
      Highway (fun i => orbit v (117943+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x015
