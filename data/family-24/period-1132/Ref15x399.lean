import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x399 206 0xe00000000000100000100200000100200300000100000100200300400500600700800900000100200000100000000000100000000100000000000000100200300000000100000100000100000000100200000100000000100000000100200000000100200300000000100200000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 9917
#last_grid gridRef15x399 runRef15x399

namespace Ref15x399
def rule := Lift.literal 205 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 157, 159, 161, 162, 166, 167, 168, 169, 171, 172, 174, 175, 176, 178, 181, 191, 193, 197, 200, 202, 203, 204]
def split : Second.Split 13 := ⟨2,4,7,8,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000000100000100200000100200300000100000100200300400500600700800900000100200000100000000000100000000100000000000000100200300000000100000100000100000000100200000100000000100000000100200000000100200300000000100200000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 206 schedule :=
  Lift.checked (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 157, 159, 161, 162, 166, 167, 168, 169, 171, 172, 174, 175, 176, 178, 181, 191, 193, 197, 200, 202, 203, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=205) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 157, 159, 161, 162, 166, 167, 168, 169, 171, 172, 174, 175, 176, 178, 181, 191, 193, 197, 200, 202, 203, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 206 schedule 9917 (start 20) gridRef15x399 := runRef15x399

theorem grid : Lift.gate 206 15 20 frame split 72355
    (Carrier.stop 206 schedule gridRef15x399) = true := by decide +kernel

theorem entered : Lift.Entry rule 72355 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-16,43,38⟩ 205 20 72355
    (Carrier.stop 206 schedule gridRef15x399) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72355 ≤ 205 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72355 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 136, 137, 141, 142, 145, 146, 148, 149, 151, 154, 155, 157, 159, 161, 162, 166, 167, 168, 169, 171, 172, 174, 175, 176, 178, 181, 191, 193, 197, 200, 202, 203, 204]

theorem transferred : RawEntry witness split 72355 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72355 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72355 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=72355) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72355+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=72355) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 205 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72355 frame ∧
      Highway (fun i => orbit v (72355+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=205) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x399
