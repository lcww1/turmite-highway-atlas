import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x042 224 0xf01000000000100000100200300400000100200000100200000100200000000000000100000000100200000000100000100000000100200000100200000000100000000100000100200300400000000000000000000100200000000100200300400500600700800000000000100000000000000000000100200000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 11831
#last_grid gridRef16x042 runRef16x042

namespace Ref16x042
def rule := Lift.literal 223 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 145, 146, 147, 148, 149, 150, 152, 153, 154, 163, 164, 167, 168, 169, 170, 171, 172, 177, 179, 180, 182, 183, 186, 189, 190, 192, 194, 195, 198, 199, 201, 202, 203, 204, 207, 210, 213, 218, 220, 221]
def split : Second.Split 14 := ⟨11,10,2,0,2,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xf01000000000100000100200300400000100200000100200000100200000000000000100000000100200000000100000100000000100200000100200000000100000000100000100200300400000000000000000000100200000000100200300400500600700800000000000100000000000000000000100200000100200000100000100000100000100000100000100200000000100000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 224 schedule :=
  Lift.checked (k:=223) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 145, 146, 147, 148, 149, 150, 152, 153, 154, 163, 164, 167, 168, 169, 170, 171, 172, 177, 179, 180, 182, 183, 186, 189, 190, 192, 194, 195, 198, 199, 201, 202, 203, 204, 207, 210, 213, 218, 220, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=223) (rs:=[14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 145, 146, 147, 148, 149, 150, 152, 153, 154, 163, 164, 167, 168, 169, 170, 171, 172, 177, 179, 180, 182, 183, 186, 189, 190, 192, 194, 195, 198, 199, 201, 202, 203, 204, 207, 210, 213, 218, 220, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 224 schedule 11831 (start 20) gridRef16x042 := runRef16x042

theorem grid : Lift.gate 224 13 20 frame split 89115
    (Carrier.stop 224 schedule gridRef16x042) = true := by decide +kernel

theorem entered : Lift.Entry rule 89115 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-14,41,44⟩ 223 20 89115
    (Carrier.stop 224 schedule gridRef16x042) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 89115 ≤ 223 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 89115 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [14, 30, 46, 62, 78, 93, 94, 97, 98, 101, 103, 105, 106, 109, 110, 112, 113, 114, 115, 116, 117, 123, 125, 126, 129, 131, 133, 135, 137, 139, 142, 145, 146, 147, 148, 149, 150, 152, 153, 154, 163, 164, 167, 168, 169, 170, 171, 172, 177, 179, 180, 182, 183, 186, 189, 190, 192, 194, 195, 198, 199, 201, 202, 203, 204, 207, 210, 213, 218, 220, 221]

theorem transferred : RawEntry witness split 89115 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 89115 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 89115 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=89115) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (89115+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=89115) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 223 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 89115 frame ∧
      Highway (fun i => orbit v (89115+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=223) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x042
