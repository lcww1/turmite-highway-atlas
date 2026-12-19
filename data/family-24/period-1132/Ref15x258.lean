import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x258 183 0xe00f01001100000100000100200000000000100200000100000000100000100200000100000000000000000000000100000100200300400000100000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 33 "" 16384 6992
#last_grid gridRef15x258 runRef15x258

namespace Ref15x258
def rule := Lift.literal 182 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 145, 150, 152, 153, 154, 155, 156, 157, 158, 160, 163, 165, 166, 168, 171, 172, 173, 176, 178]
def split : Second.Split 13 := ⟨9,5,7,1,6,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00f01001100000100000100200000000000100200000100000000100000100200000100000000000000000000000100000100200300400000100000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 145, 150, 152, 153, 154, 155, 156, 157, 158, 160, 163, 165, 166, 168, 171, 172, 173, 176, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 145, 150, 152, 153, 154, 155, 156, 157, 158, 160, 163, 165, 166, 168, 171, 172, 173, 176, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 6992 (start 33) gridRef15x258 := runRef15x258

theorem grid : Lift.gate 183 14 33 frame split 57005
    (Carrier.stop 183 schedule gridRef15x258) = true := by decide +kernel

theorem entered : Lift.Entry rule 57005 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-14,46,37⟩ 182 33 57005
    (Carrier.stop 183 schedule gridRef15x258) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57005 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57005 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 145, 150, 152, 153, 154, 155, 156, 157, 158, 160, 163, 165, 166, 168, 171, 172, 173, 176, 178]

theorem transferred : RawEntry witness split 57005 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57005 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57005 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57005) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57005+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57005) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57005 frame ∧
      Highway (fun i => orbit v (57005+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x258
