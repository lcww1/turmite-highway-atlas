import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x600 163 0xd00e00000000100000000100000100200000000100000100200000000000000100200000100200300000100200300000100200300400000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 19 "" 16384 2959
#last_grid gridRef14x600 runRef14x600

namespace Ref14x600
def rule := Lift.literal 162 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 135, 139, 142, 143, 144, 145, 148, 150, 151, 154, 156, 157, 159, 160]
def split : Second.Split 12 := ⟨4,2,2,5,8,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xd00e00000000100000000100000100200000000100000100200000000000000100200000100200300000100200300000100200300400000100200300000100000100000100000100000100000000000100000100000000100000000100000100000000100000100200000000000000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 135, 139, 142, 143, 144, 145, 148, 150, 151, 154, 156, 157, 159, 160]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=162) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 135, 139, 142, 143, 144, 145, 148, 150, 151, 154, 156, 157, 159, 160]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 2959 (start 19) gridRef14x600 := runRef14x600

theorem grid : Lift.gate 163 13 19 frame split 25395
    (Carrier.stop 163 schedule gridRef14x600) = true := by decide +kernel

theorem entered : Lift.Entry rule 25395 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-12,27,29⟩ 162 19 25395
    (Carrier.stop 163 schedule gridRef14x600) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25395 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25395 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 160 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 90, 91, 92, 95, 97, 98, 100, 102, 103, 105, 106, 108, 110, 111, 112, 114, 116, 118, 120, 122, 126, 131, 135, 139, 142, 143, 144, 145, 148, 150, 151, 154, 156, 157, 159, 160]

theorem transferred : RawEntry witness split 25395 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25395 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25395 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25395) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25395+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25395) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25395 frame ∧
      Highway (fun i => orbit v (25395+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x600
