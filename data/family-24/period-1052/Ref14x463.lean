import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x463 218 0xd00000000000100000100000000000000000100200300000000000000100000100000000100200000100000000100200300000100200000100200000000100200300400000100000000000000000000000100200000000100200300400500600700000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 10610
#last_grid gridRef14x463 runRef14x463

namespace Ref14x463
def rule := Lift.literal 217 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 160, 161, 164, 165, 166, 167, 168, 169, 170, 172, 177, 178, 181, 184, 188, 189, 191, 194, 195, 197, 199, 200, 201, 202, 206, 207, 208, 209, 210, 212, 214, 215, 216]
def split : Second.Split 12 := ⟨6,8,4,3,2,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-22),.south⟩
def schedule := 0xd00000000000100000100000000000000000100200300000000000000100000100000000100200000100000000100200300000100200000100200000000100200300400000100000000000000000000000100200000000100200300400500600700000100200300400500000100000000000000000000100200300400000000000000100200300400000100200300000100200000000000000100200000100200000100000100000100000000000100200300400500600000000000100000100000000100200000100200000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 218 schedule :=
  Lift.checked (k:=217) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 160, 161, 164, 165, 166, 167, 168, 169, 170, 172, 177, 178, 181, 184, 188, 189, 191, 194, 195, 197, 199, 200, 201, 202, 206, 207, 208, 209, 210, 212, 214, 215, 216]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=217) (rs:=[12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 160, 161, 164, 165, 166, 167, 168, 169, 170, 172, 177, 178, 181, 184, 188, 189, 191, 194, 195, 197, 199, 200, 201, 202, 206, 207, 208, 209, 210, 212, 214, 215, 216]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 218 schedule 10610 (start 20) gridRef14x463 := runRef14x463

theorem grid : Lift.gate 218 20 20 frame split 85309
    (Carrier.stop 218 schedule gridRef14x463) = true := by decide +kernel

theorem entered : Lift.Entry rule 85309 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-30,37,49⟩ 217 20 85309
    (Carrier.stop 218 schedule gridRef14x463) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85309 ≤ 217 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85309 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 216 [12, 26, 40, 54, 68, 81, 82, 85, 88, 89, 91, 93, 94, 95, 102, 103, 104, 106, 108, 110, 113, 116, 117, 118, 119, 122, 126, 131, 132, 133, 134, 139, 140, 141, 142, 143, 144, 146, 152, 160, 161, 164, 165, 166, 167, 168, 169, 170, 172, 177, 178, 181, 184, 188, 189, 191, 194, 195, 197, 199, 200, 201, 202, 206, 207, 208, 209, 210, 212, 214, 215, 216]

theorem transferred : RawEntry witness split 85309 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85309 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85309 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=85309) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85309+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=85309) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 217 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85309 frame ∧
      Highway (fun i => orbit v (85309+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=217) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x463
