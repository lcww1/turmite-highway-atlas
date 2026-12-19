import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x529 217 0xe00000000100200300400500600000100000100000000000100200300400500600700800000100200000000000000100000000100000000100000100000100200000100000100000000000000100200000000100200300400500600000100200300000000000000000100000100000000100000100200300000100200000100000100000000100000100200000100000000100200300000100000000000100200300000000100000000000000000100200300000100000000100000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 23 "" 16384 9447
#last_grid gridRef15x529 runRef15x529

namespace Ref15x529
def rule := Lift.literal 216 [13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 201, 202, 203, 205, 207, 214, 215]
def split : Second.Split 13 := ⟨7,10,2,3,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,21),.west⟩
def schedule := 0xe00000000100200300400500600000100000100000000000100200300400500600700800000100200000000000000100000000100000000100000100000100200000100000100000000000000100200000000100200300400500600000100200300000000000000000100000100000000100000100200300000100200000100000100000000100000100200000100000000100200300000100000000000100200300000000100000000000000000100200300000100000000100000000100200000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 201, 202, 203, 205, 207, 214, 215]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=216) (rs:=[13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 201, 202, 203, 205, 207, 214, 215]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 9447 (start 23) gridRef15x529 := runRef15x529

theorem grid : Lift.gate 217 16 23 frame split 71770
    (Carrier.stop 217 schedule gridRef15x529) = true := by decide +kernel

theorem entered : Lift.Entry rule 71770 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-15,42,41⟩ 216 23 71770
    (Carrier.stop 217 schedule gridRef15x529) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 71770 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 71770 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 215 [13, 28, 43, 58, 73, 88, 91, 92, 94, 95, 97, 101, 102, 103, 104, 105, 107, 108, 112, 113, 114, 116, 120, 121, 123, 126, 128, 129, 131, 133, 136, 140, 142, 143, 145, 147, 148, 149, 150, 151, 155, 162, 163, 166, 167, 168, 169, 171, 173, 176, 178, 180, 181, 183, 184, 186, 187, 188, 189, 192, 201, 202, 203, 205, 207, 214, 215]

theorem transferred : RawEntry witness split 71770 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 71770 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 71770 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=71770) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (71770+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=71770) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 71770 frame ∧
      Highway (fun i => orbit v (71770+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x529
