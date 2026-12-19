import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x882 203 0xe00000000000100000100000100200300000000000000000100200000000100200000100000000000100000000000000000000000000000000000000000100000000000100000000000000000000100000100000100000000100000000000100200300400500000100000000000100200000000000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 16 "" 16384 6667
#last_grid gridRef15x882 runRef15x882

namespace Ref15x882
def rule := Lift.literal 202 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 130, 131, 132, 134, 140, 141, 142, 144, 145, 147, 149, 151, 152, 153, 154, 155, 156, 158, 159, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 180, 183, 184, 187, 188, 189, 190, 191, 195, 197, 199, 200, 201]
def split : Second.Split 13 := ⟨5,8,13,5,3,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xe00000000000100000100000100200300000000000000000100200000000100200000100000000000100000000000000000000000000000000000000000100000000000100000000000000000000100000100000100000000100000000000100200300400500000100000000000100200000000000000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 130, 131, 132, 134, 140, 141, 142, 144, 145, 147, 149, 151, 152, 153, 154, 155, 156, 158, 159, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 180, 183, 184, 187, 188, 189, 190, 191, 195, 197, 199, 200, 201]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=202) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 130, 131, 132, 134, 140, 141, 142, 144, 145, 147, 149, 151, 152, 153, 154, 155, 156, 158, 159, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 180, 183, 184, 187, 188, 189, 190, 191, 195, 197, 199, 200, 201]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 6667 (start 16) gridRef15x882 := runRef15x882

theorem grid : Lift.gate 203 13 16 frame split 56651
    (Carrier.stop 203 schedule gridRef15x882) = true := by decide +kernel

theorem entered : Lift.Entry rule 56651 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-20,36,35⟩ 202 16 56651
    (Carrier.stop 203 schedule gridRef15x882) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56651 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56651 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 201 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 125, 126, 127, 130, 131, 132, 134, 140, 141, 142, 144, 145, 147, 149, 151, 152, 153, 154, 155, 156, 158, 159, 160, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 176, 177, 178, 180, 183, 184, 187, 188, 189, 190, 191, 195, 197, 199, 200, 201]

theorem transferred : RawEntry witness split 56651 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56651 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56651 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=56651) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56651+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=56651) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56651 frame ∧
      Highway (fun i => orbit v (56651+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x882
