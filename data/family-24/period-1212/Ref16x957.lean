import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x957 243 0xf00000100000100200000100200000000100000000000000000000000100000000100000100000000100000000100200000100200000000000100000000000100000000100200300000100200300000000100000000000100200300000000100000000100200000100000100000100000100200000100200300400000000000100200000000000100200000100200000000000100000100200000100200000100000100200300400500000100000000100200300000100200300000000100000100200000000100200300400500000100000100000000000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 20 "" 16384 9657
#last_grid gridRef16x957 runRef16x957

namespace Ref16x957
def rule := Lift.literal 242 [14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 210, 213, 214, 216, 217, 219, 221, 222, 224, 225, 226, 227, 228, 229, 230, 232, 233, 236, 239, 241]
def split : Second.Split 14 := ⟨7,1,2,4,11,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xf00000100000100200000100200000000100000000000000000000000100000000100000100000000100000000100200000100200000000000100000000000100000000100200300000100200300000000100000000000100200300000000100000000100200000100000100000100000100200000100200300400000000000100200000000000100200000100200000000000100000100200000100200000100000100200300400500000100000000100200300000100200300000000100000100200000000100200300400500000100000100000000000100200300000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 210, 213, 214, 216, 217, 219, 221, 222, 224, 225, 226, 227, 228, 229, 230, 232, 233, 236, 239, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=242) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 210, 213, 214, 216, 217, 219, 221, 222, 224, 225, 226, 227, 228, 229, 230, 232, 233, 236, 239, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 9657 (start 20) gridRef16x957 := runRef16x957

theorem grid : Lift.gate 243 21 20 frame split 89327
    (Carrier.stop 243 schedule gridRef16x957) = true := by decide +kernel

theorem entered : Lift.Entry rule 89327 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-20,45,48⟩ 242 20 89327
    (Carrier.stop 243 schedule gridRef16x957) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 89327 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 89327 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [14, 30, 46, 62, 78, 93, 94, 95, 99, 100, 101, 103, 105, 111, 112, 115, 117, 118, 122, 126, 127, 129, 135, 137, 140, 143, 145, 146, 147, 150, 153, 154, 155, 158, 159, 160, 165, 168, 170, 172, 174, 177, 178, 180, 181, 185, 186, 187, 189, 190, 194, 198, 199, 201, 202, 203, 205, 206, 207, 210, 213, 214, 216, 217, 219, 221, 222, 224, 225, 226, 227, 228, 229, 230, 232, 233, 236, 239, 241]

theorem transferred : RawEntry witness split 89327 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 89327 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 89327 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=89327) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (89327+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=89327) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 89327 frame ∧
      Highway (fun i => orbit v (89327+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x957
