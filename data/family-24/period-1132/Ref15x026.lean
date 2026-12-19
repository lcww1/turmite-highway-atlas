import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x026 163 0xe00f01001100000100000100200300400500600000000000100200300400500000100200300400500600000100000100000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2586
#last_grid gridRef15x026 runRef15x026

namespace Ref15x026
def rule := Lift.literal 162 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 147, 148, 149, 156, 158]
def split : Second.Split 13 := ⟨0,1,12,10,10,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(23,-7),.east⟩
def schedule := 0xe00f01001100000100000100200300400500600000000000100200300400500000100200300400500600000100000100000000100000100200300000000000100000000000100200300000000100000000100200000000100200300000000000000100000000000000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 147, 148, 149, 156, 158]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=162) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 147, 148, 149, 156, 158]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 2586 (start 11) gridRef15x026 := runRef15x026

theorem grid : Lift.gate 163 18 11 frame split 26882
    (Carrier.stop 163 schedule gridRef15x026) = true := by decide +kernel

theorem entered : Lift.Entry rule 26882 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-13,32,27⟩ 162 11 26882
    (Carrier.stop 163 schedule gridRef15x026) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26882 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26882 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 158 [13, 28, 43, 58, 73, 87, 88, 89, 93, 94, 95, 96, 98, 99, 100, 101, 105, 106, 109, 110, 112, 113, 117, 118, 119, 121, 122, 123, 127, 129, 130, 132, 134, 141, 147, 148, 149, 156, 158]

theorem transferred : RawEntry witness split 26882 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26882 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26882 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=26882) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26882+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=26882) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26882 frame ∧
      Highway (fun i => orbit v (26882+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x026
