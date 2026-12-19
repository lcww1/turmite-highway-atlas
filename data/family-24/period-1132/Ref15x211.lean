import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x211 214 0xe00000000000100000000000100200000100200300400000100000100200300000100000000100200000000100000100200300400500000100200300400500600700800900a00b00c00d00000000100000100000000000100000000000000100000100000100200300400500000100200300400500600000100000100000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 8279
#last_grid gridRef15x211 runRef15x211

namespace Ref15x211
def rule := Lift.literal 213 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 147, 149, 151, 152, 153, 154, 156, 157, 158, 160, 162, 163, 177, 183, 185, 186, 189, 190, 192, 196, 198, 203, 206, 207, 208, 210, 211, 212]
def split : Second.Split 13 := ⟨1,3,1,9,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(24,-8),.east⟩
def schedule := 0xe00000000000100000000000100200000100200300400000100000100200300000100000000100200000000100000100200300400500000100200300400500600700800900a00b00c00d00000000100000100000000000100000000000000100000100000100200300400500000100200300400500600000100000100000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 147, 149, 151, 152, 153, 154, 156, 157, 158, 160, 162, 163, 177, 183, 185, 186, 189, 190, 192, 196, 198, 203, 206, 207, 208, 210, 211, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 147, 149, 151, 152, 153, 154, 156, 157, 158, 160, 162, 163, 177, 183, 185, 186, 189, 190, 192, 196, 198, 203, 206, 207, 208, 210, 211, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 8279 (start 13) gridRef15x211 := runRef15x211

theorem grid : Lift.gate 214 19 13 frame split 61388
    (Carrier.stop 214 schedule gridRef15x211) = true := by decide +kernel

theorem entered : Lift.Entry rule 61388 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-15,37,37⟩ 213 13 61388
    (Carrier.stop 214 schedule gridRef15x211) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61388 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61388 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 147, 149, 151, 152, 153, 154, 156, 157, 158, 160, 162, 163, 177, 183, 185, 186, 189, 190, 192, 196, 198, 203, 206, 207, 208, 210, 211, 212]

theorem transferred : RawEntry witness split 61388 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61388 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61388 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61388) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61388+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61388) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61388 frame ∧
      Highway (fun i => orbit v (61388+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x211
