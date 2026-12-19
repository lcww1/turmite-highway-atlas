import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x272 189 0xe00000100000100200000000000000000100000100200000100200300000000000100000100000100200000100000100000100200300000000000100200300000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 4575
#last_grid gridRef15x272 runRef15x272

namespace Ref15x272
def rule := Lift.literal 188 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 160, 163, 165, 167, 168, 169, 173, 176, 178, 179, 180, 181, 182, 185, 187]
def split : Second.Split 13 := ⟨9,4,7,1,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100000100200000000000000000100000100200000100200300000000000100000100000100200000100000100000100200300000000000100200300000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 160, 163, 165, 167, 168, 169, 173, 176, 178, 179, 180, 181, 182, 185, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=188) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 160, 163, 165, 167, 168, 169, 173, 176, 178, 179, 180, 181, 182, 185, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 4575 (start 20) gridRef15x272 := runRef15x272

theorem grid : Lift.gate 189 13 20 frame split 39855
    (Carrier.stop 189 schedule gridRef15x272) = true := by decide +kernel

theorem entered : Lift.Entry rule 39855 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-14,33,31⟩ 188 20 39855
    (Carrier.stop 189 schedule gridRef15x272) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39855 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39855 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 160, 163, 165, 167, 168, 169, 173, 176, 178, 179, 180, 181, 182, 185, 187]

theorem transferred : RawEntry witness split 39855 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39855 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39855 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=39855) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39855+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=39855) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39855 frame ∧
      Highway (fun i => orbit v (39855+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x272
