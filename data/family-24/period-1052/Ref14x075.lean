import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x075 242 0xd00000000100200300000100000100200300400000000000100000000100000100000000100000100200000000000100200300000100000000000000000100200000000100200000100000000100000100000000100200300400500000000000000000000100000100000100000100000100000000000100200000100000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 14159
#last_grid gridRef14x075 runRef14x075

namespace Ref14x075
def rule := Lift.literal 241 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 160, 163, 164, 165, 167, 169, 171, 173, 175, 176, 177, 178, 179, 180, 186, 187, 189, 191, 192, 194, 197, 198, 201, 202, 203, 204, 205, 207, 211, 212, 213, 216, 218, 219, 221, 223, 224, 226, 227, 228, 233, 235, 239, 240]
def split : Second.Split 12 := ⟨9,5,2,0,5,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-17),.south⟩
def schedule := 0xd00000000100200300000100000100200300400000000000100000000100000100000000100000100200000000000100200300000100000000000000000100200000000100200000100000000100000100000000100200300400500000000000000000000100000100000100000100000100000000000100200000100000000100200300400000000100200300400000100000000000000000000000100000000100200000100000000100200000100000100200300400500000100200000000100200300400500600700000000000000100000000100000100000100000000100000000000100000100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 160, 163, 164, 165, 167, 169, 171, 173, 175, 176, 177, 178, 179, 180, 186, 187, 189, 191, 192, 194, 197, 198, 201, 202, 203, 204, 205, 207, 211, 212, 213, 216, 218, 219, 221, 223, 224, 226, 227, 228, 233, 235, 239, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=241) (rs:=[12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 160, 163, 164, 165, 167, 169, 171, 173, 175, 176, 177, 178, 179, 180, 186, 187, 189, 191, 192, 194, 197, 198, 201, 202, 203, 204, 205, 207, 211, 212, 213, 216, 218, 219, 221, 223, 224, 226, 227, 228, 233, 235, 239, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 14159 (start 23) gridRef14x075 := runRef14x075

theorem grid : Lift.gate 242 18 23 frame split 99379
    (Carrier.stop 242 schedule gridRef14x075) = true := by decide +kernel

theorem entered : Lift.Entry rule 99379 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-23,48,50⟩ 241 23 99379
    (Carrier.stop 242 schedule gridRef14x075) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 99379 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 99379 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [12, 26, 40, 54, 68, 85, 87, 89, 90, 91, 93, 94, 96, 98, 100, 101, 103, 104, 105, 106, 114, 115, 118, 124, 126, 129, 130, 132, 135, 136, 138, 139, 140, 141, 142, 143, 144, 146, 151, 152, 157, 158, 160, 163, 164, 165, 167, 169, 171, 173, 175, 176, 177, 178, 179, 180, 186, 187, 189, 191, 192, 194, 197, 198, 201, 202, 203, 204, 205, 207, 211, 212, 213, 216, 218, 219, 221, 223, 224, 226, 227, 228, 233, 235, 239, 240]

theorem transferred : RawEntry witness split 99379 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 99379 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 99379 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=99379) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (99379+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=99379) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 99379 frame ∧
      Highway (fun i => orbit v (99379+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x075
