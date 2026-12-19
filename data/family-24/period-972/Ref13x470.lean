import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x470 191 0xc00d00000100200000000000100200300400500000100000000100000100200000000000000000100200300400500600700000000000100200300400500000000100200000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300000100000000000100000000000000100000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 3403
#last_grid gridRef13x470 runRef13x470

namespace Ref13x470
def rule := Lift.literal 190 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 130, 143, 145, 148, 149, 155, 156, 157, 165, 166, 167, 168, 169, 172, 174, 175, 177, 183, 184, 185, 188]
def split : Second.Split 11 := ⟨3,9,2,5,0,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xc00d00000100200000000000100200300400500000100000000100000100200000000000000000100200300400500600700000000000100200300400500000000100200000100000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300000100000000000100000000000000100000100200300400000000100200300400000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 130, 143, 145, 148, 149, 155, 156, 157, 165, 166, 167, 168, 169, 172, 174, 175, 177, 183, 184, 185, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=190) (rs:=[11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 130, 143, 145, 148, 149, 155, 156, 157, 165, 166, 167, 168, 169, 172, 174, 175, 177, 183, 184, 185, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 3403 (start 17) gridRef13x470 := runRef13x470

theorem grid : Lift.gate 191 13 17 frame split 34403
    (Carrier.stop 191 schedule gridRef13x470) = true := by decide +kernel

theorem entered : Lift.Entry rule 34403 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-14,29,34⟩ 190 17 34403
    (Carrier.stop 191 schedule gridRef13x470) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34403 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34403 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [11, 24, 37, 50, 63, 75, 77, 82, 83, 88, 90, 91, 92, 93, 95, 96, 97, 99, 103, 117, 130, 143, 145, 148, 149, 155, 156, 157, 165, 166, 167, 168, 169, 172, 174, 175, 177, 183, 184, 185, 188]

theorem transferred : RawEntry witness split 34403 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34403 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34403 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=34403) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34403+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=34403) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34403 frame ∧
      Highway (fun i => orbit v (34403+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x470
