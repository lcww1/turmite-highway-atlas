import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x056 249 0xd00000000000000100000100200000000100200300000000100200000100200300000100200000100200300000000100000100200000100000100200300000000100200000100200300000100200000100000000100000000100200000000000100200300000100200300000000100200000000000100200000100000100200000000100000100200000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 26 "" 16384 15821
#last_grid gridRef14x056 runRef14x056

namespace Ref14x056
def rule := Lift.literal 248 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 199, 203, 206, 207, 211, 213, 216, 218, 219, 223, 226, 230, 233, 234, 238, 239, 242, 244, 245, 246, 247]
def split : Second.Split 12 := ⟨0,4,4,9,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-21),.south⟩
def schedule := 0xd00000000000000100000100200000000100200300000000100200000100200300000100200000100200300000000100000100200000100000100200300000000100200000100200300000100200000100000000100000000100200000000000100200300000100200300000000100200000000000100200000100000100200000000100000100200000000100200300000000100200300000000100200000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 249 schedule :=
  Lift.checked (k:=248) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 199, 203, 206, 207, 211, 213, 216, 218, 219, 223, 226, 230, 233, 234, 238, 239, 242, 244, 245, 246, 247]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=248) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 199, 203, 206, 207, 211, 213, 216, 218, 219, 223, 226, 230, 233, 234, 238, 239, 242, 244, 245, 246, 247]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 249 schedule 15821 (start 26) gridRef14x056 := runRef14x056

theorem grid : Lift.gate 249 18 26 frame split 104507
    (Carrier.stop 249 schedule gridRef14x056) = true := by decide +kernel

theorem entered : Lift.Entry rule 104507 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-27,49,56⟩ 248 26 104507
    (Carrier.stop 249 schedule gridRef14x056) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104507 ≤ 248 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104507 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 247 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 146, 147, 151, 152, 156, 157, 160, 162, 163, 166, 168, 171, 172, 173, 176, 177, 181, 185, 186, 187, 190, 191, 193, 194, 196, 199, 203, 206, 207, 211, 213, 216, 218, 219, 223, 226, 230, 233, 234, 238, 239, 242, 244, 245, 246, 247]

theorem transferred : RawEntry witness split 104507 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104507 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104507 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=104507) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104507+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=104507) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 248 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 104507 frame ∧
      Highway (fun i => orbit v (104507+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=248) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x056
