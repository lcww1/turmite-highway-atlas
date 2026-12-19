import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x449 180 0xe00000100000000000000000100000000000100000100200300000000000000000100200300400000000100200300000000100200000100200000000100000100000100000100000100000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2736
#last_grid gridRef15x449 runRef15x449

namespace Ref15x449
def rule := Lift.literal 179 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 136, 138, 140, 141, 144, 147, 148, 152, 153, 158, 159, 160, 161, 162, 166, 168, 169, 170, 172, 173, 174, 175, 176, 178]
def split : Second.Split 13 := ⟨8,3,12,2,8,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xe00000100000000000000000100000000000100000100200300000000000000000100200300400000000100200300000000100200000100200000000100000100000100000100000100000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 136, 138, 140, 141, 144, 147, 148, 152, 153, 158, 159, 160, 161, 162, 166, 168, 169, 170, 172, 173, 174, 175, 176, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=179) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 136, 138, 140, 141, 144, 147, 148, 152, 153, 158, 159, 160, 161, 162, 166, 168, 169, 170, 172, 173, 174, 175, 176, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 2736 (start 11) gridRef15x449 := runRef15x449

theorem grid : Lift.gate 180 22 11 frame split 29662
    (Carrier.stop 180 schedule gridRef15x449) = true := by decide +kernel

theorem entered : Lift.Entry rule 29662 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,30,34⟩ 179 11 29662
    (Carrier.stop 180 schedule gridRef15x449) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29662 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29662 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 136, 138, 140, 141, 144, 147, 148, 152, 153, 158, 159, 160, 161, 162, 166, 168, 169, 170, 172, 173, 174, 175, 176, 178]

theorem transferred : RawEntry witness split 29662 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29662 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29662 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=29662) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29662+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=29662) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29662 frame ∧
      Highway (fun i => orbit v (29662+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x449
