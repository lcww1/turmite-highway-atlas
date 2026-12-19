import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1248 203 0x1001100000000100000100000100200300000000000000100200000000100000100200000100000100000000100200000100200300000100000100200300400000000000100000000000100000000000000100200000000100200000000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 22 "" 16384 4101
#last_grid gridRef17x1248 runRef17x1248

namespace Ref17x1248
def rule := Lift.literal 202 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 145, 146, 149, 150, 151, 152, 154, 155, 156, 158, 159, 160, 165, 167, 171, 174, 175, 177, 179, 182, 184, 185, 188, 189, 190, 191, 195, 197, 199, 200]
def split : Second.Split 15 := ⟨7,5,15,5,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0x1001100000000100000100000100200300000000000000100200000000100000100200000100000100000000100200000100200300000100000100200300400000000000100000000000100000000000000100200000000100200000000000000100200000100200300000100200300400500600700800000000000000000000000100200300400500600000000000000100200300000100200000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 203 schedule :=
  Lift.checked (k:=202) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 145, 146, 149, 150, 151, 152, 154, 155, 156, 158, 159, 160, 165, 167, 171, 174, 175, 177, 179, 182, 184, 185, 188, 189, 190, 191, 195, 197, 199, 200]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=202) (rs:=[15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 145, 146, 149, 150, 151, 152, 154, 155, 156, 158, 159, 160, 165, 167, 171, 174, 175, 177, 179, 182, 184, 185, 188, 189, 190, 191, 195, 197, 199, 200]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 203 schedule 4101 (start 22) gridRef17x1248 := runRef17x1248

theorem grid : Lift.gate 203 14 22 frame split 56263
    (Carrier.stop 203 schedule gridRef17x1248) = true := by decide +kernel

theorem entered : Lift.Entry rule 56263 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-19,43,36⟩ 202 22 56263
    (Carrier.stop 203 schedule gridRef17x1248) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 56263 ≤ 202 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 56263 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 200 [15, 32, 49, 66, 83, 99, 100, 103, 107, 108, 109, 110, 117, 118, 119, 120, 121, 122, 123, 132, 136, 139, 140, 141, 142, 145, 146, 149, 150, 151, 152, 154, 155, 156, 158, 159, 160, 165, 167, 171, 174, 175, 177, 179, 182, 184, 185, 188, 189, 190, 191, 195, 197, 199, 200]

theorem transferred : RawEntry witness split 56263 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 56263 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 56263 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=56263) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (56263+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=56263) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 202 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 56263 frame ∧
      Highway (fun i => orbit v (56263+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=202) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1248
