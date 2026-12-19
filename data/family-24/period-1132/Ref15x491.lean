import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x491 185 0xe00f00000000100200000000000000100000100200000000100000000100200000100000100200300000000000100200300000000100000100000100200000100200000100000100000000100200000000000000000100200000100000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2706
#last_grid gridRef15x491 runRef15x491

namespace Ref15x491
def rule := Lift.literal 184 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 128, 129, 130, 131, 132, 135, 136, 138, 140, 143, 146, 148, 150, 151, 155, 156, 157, 161, 163, 166, 167, 169, 170, 173, 175, 176, 177, 178, 181, 182]
def split : Second.Split 13 := ⟨8,0,12,2,11,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xe00f00000000100200000000000000100000100200000000100000000100200000100000100200300000000000100200300000000100000100000100200000100200000100000100000000100200000000000000000100200000100000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 128, 129, 130, 131, 132, 135, 136, 138, 140, 143, 146, 148, 150, 151, 155, 156, 157, 161, 163, 166, 167, 169, 170, 173, 175, 176, 177, 178, 181, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=184) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 128, 129, 130, 131, 132, 135, 136, 138, 140, 143, 146, 148, 150, 151, 155, 156, 157, 161, 163, 166, 167, 169, 170, 173, 175, 176, 177, 178, 181, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 2706 (start 11) gridRef15x491 := runRef15x491

theorem grid : Lift.gate 185 22 11 frame split 27894
    (Carrier.stop 185 schedule gridRef15x491) = true := by decide +kernel

theorem entered : Lift.Entry rule 27894 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,30,32⟩ 184 11 27894
    (Carrier.stop 185 schedule gridRef15x491) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27894 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27894 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 125, 128, 129, 130, 131, 132, 135, 136, 138, 140, 143, 146, 148, 150, 151, 155, 156, 157, 161, 163, 166, 167, 169, 170, 173, 175, 176, 177, 178, 181, 182]

theorem transferred : RawEntry witness split 27894 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27894 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27894 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=27894) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27894+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=27894) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27894 frame ∧
      Highway (fun i => orbit v (27894+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x491
