import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x683 198 0xd00000100000100000000100000100200300000100200000100000000100200000000100200000000100200300400000000000100000000000100200000100200000100000100200300400500000000000000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 4273
#last_grid gridRef14x683 runRef14x683

namespace Ref14x683
def rule := Lift.literal 197 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 145, 146, 152, 154, 157, 160, 161, 162, 164, 165, 166, 171, 172, 175, 176, 179, 180, 182, 185, 189, 191, 192, 194, 196]
def split : Second.Split 12 := ⟨4,8,7,5,2,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00000100000100000000100000100200300000100200000100000000100200000000100200000000100200300400000000000100000000000100200000100200000100000100200300400500000000000000100000100000100200300000100200300000000100000100200300000000100000000100200300400500600000100000000100200300400000000100200000100200000100000000000100200000100200000100000000100000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 145, 146, 152, 154, 157, 160, 161, 162, 164, 165, 166, 171, 172, 175, 176, 179, 180, 182, 185, 189, 191, 192, 194, 196]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=197) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 145, 146, 152, 154, 157, 160, 161, 162, 164, 165, 166, 171, 172, 175, 176, 179, 180, 182, 185, 189, 191, 192, 194, 196]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 4273 (start 19) gridRef14x683 := runRef14x683

theorem grid : Lift.gate 198 13 19 frame split 34703
    (Carrier.stop 198 schedule gridRef14x683) = true := by decide +kernel

theorem entered : Lift.Entry rule 34703 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-18,35,28⟩ 197 19 34703
    (Carrier.stop 198 schedule gridRef14x683) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34703 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34703 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 196 [12, 26, 40, 54, 68, 81, 82, 83, 85, 86, 88, 91, 94, 95, 96, 98, 101, 104, 105, 110, 111, 113, 120, 121, 123, 124, 128, 130, 131, 135, 139, 141, 143, 144, 145, 146, 152, 154, 157, 160, 161, 162, 164, 165, 166, 171, 172, 175, 176, 179, 180, 182, 185, 189, 191, 192, 194, 196]

theorem transferred : RawEntry witness split 34703 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34703 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34703 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34703) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34703+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34703) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 197 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34703 frame ∧
      Highway (fun i => orbit v (34703+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=197) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x683
