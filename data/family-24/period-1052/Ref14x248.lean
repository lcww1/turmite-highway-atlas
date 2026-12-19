import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x248 213 0xd00e00000000000000000100200300000100200000100000000000000100000000100200300400500600000100000000000000100200000000100000000100000000000000100200000100000000100200300000000100000000100200000100200000000000000100000000000000100200300000000000100000100000100200000100000100200300400000100000100000100000100000000100000100200300000000000000000100200300000000100000000100000000000100200000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 25 "" 16384 13326
#last_grid gridRef14x248 runRef14x248

namespace Ref14x248
def rule := Lift.literal 212 [12, 26, 40, 54, 68, 81, 82, 84, 85, 88, 89, 90, 92, 93, 95, 96, 100, 101, 102, 103, 104, 108, 110, 111, 113, 115, 117, 119, 124, 126, 129, 131, 133, 134, 135, 139, 140, 141, 142, 144, 145, 146, 147, 150, 153, 154, 156, 157, 161, 162, 164, 167, 168, 169, 170, 172, 173, 175, 176, 179, 180, 181, 182, 184, 191, 192, 194, 195, 196, 197, 199, 202, 206, 207, 208, 209, 210]
def split : Second.Split 12 := ⟨1,8,1,8,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,13),.north⟩
def schedule := 0xd00e00000000000000000100200300000100200000100000000000000100000000100200300400500600000100000000000000100200000000100000000100000000000000100200000100000000100200300000000100000000100200000100200000000000000100000000000000100200300000000000100000100000100200000100000100200300400000100000100000100000100000000100000100200300000000000000000100200300000000100000000100000000000100200000000100000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 88, 89, 90, 92, 93, 95, 96, 100, 101, 102, 103, 104, 108, 110, 111, 113, 115, 117, 119, 124, 126, 129, 131, 133, 134, 135, 139, 140, 141, 142, 144, 145, 146, 147, 150, 153, 154, 156, 157, 161, 162, 164, 167, 168, 169, 170, 172, 173, 175, 176, 179, 180, 181, 182, 184, 191, 192, 194, 195, 196, 197, 199, 202, 206, 207, 208, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=212) (rs:=[12, 26, 40, 54, 68, 81, 82, 84, 85, 88, 89, 90, 92, 93, 95, 96, 100, 101, 102, 103, 104, 108, 110, 111, 113, 115, 117, 119, 124, 126, 129, 131, 133, 134, 135, 139, 140, 141, 142, 144, 145, 146, 147, 150, 153, 154, 156, 157, 161, 162, 164, 167, 168, 169, 170, 172, 173, 175, 176, 179, 180, 181, 182, 184, 191, 192, 194, 195, 196, 197, 199, 202, 206, 207, 208, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 13326 (start 25) gridRef14x248 := runRef14x248

theorem grid : Lift.gate 213 15 25 frame split 86451
    (Carrier.stop 213 schedule gridRef14x248) = true := by decide +kernel

theorem entered : Lift.Entry rule 86451 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-25,44,42⟩ 212 25 86451
    (Carrier.stop 213 schedule gridRef14x248) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 86451 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 86451 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [12, 26, 40, 54, 68, 81, 82, 84, 85, 88, 89, 90, 92, 93, 95, 96, 100, 101, 102, 103, 104, 108, 110, 111, 113, 115, 117, 119, 124, 126, 129, 131, 133, 134, 135, 139, 140, 141, 142, 144, 145, 146, 147, 150, 153, 154, 156, 157, 161, 162, 164, 167, 168, 169, 170, 172, 173, 175, 176, 179, 180, 181, 182, 184, 191, 192, 194, 195, 196, 197, 199, 202, 206, 207, 208, 209, 210]

theorem transferred : RawEntry witness split 86451 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 86451 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 86451 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=86451) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (86451+i)) 1052 (2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=86451) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 86451 frame ∧
      Highway (fun i => orbit v (86451+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x248
