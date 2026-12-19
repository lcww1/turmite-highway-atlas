import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x1154 228 0x1000000000100200300400500600000100200000000000000100200300400000100200300000000100200000100200300000100200300000100200300000100000000100200000000000100000000100200300000000100000000000000100200300000100200300400500600000000000100200000100200000100000000100200300000100000100200300400500600000000000100000000000100200300400000000000000100200300000100200000100200000100000100000000100200000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 18 "" 16384 10376
#last_grid gridRef17x1154 runRef17x1154

namespace Ref17x1154
def rule := Lift.literal 227 [15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 195, 199, 202, 203, 207, 212, 213, 214, 215, 218, 225, 226]
def split : Second.Split 15 := ⟨7,11,13,5,2,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,11),.north⟩
def schedule := 0x1000000000100200300400500600000100200000000000000100200300400000100200300000000100200000100200300000100200300000100200300000100000000100200000000000100000000100200300000000100000000000000100200300000100200300400500600000000000100200000100200000100000000100200300000100000100200300400500600000000000100000000000100200300400000000000000100200300000100200000100200000100000100000000100200000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 228 schedule :=
  Lift.checked (k:=227) (rs:=[15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 195, 199, 202, 203, 207, 212, 213, 214, 215, 218, 225, 226]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=227) (rs:=[15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 195, 199, 202, 203, 207, 212, 213, 214, 215, 218, 225, 226]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 228 schedule 10376 (start 18) gridRef17x1154 := runRef17x1154

theorem grid : Lift.gate 228 30 18 frame split 90315
    (Carrier.stop 228 schedule gridRef17x1154) = true := by decide +kernel

theorem entered : Lift.Entry rule 90315 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-17,40,47⟩ 227 18 90315
    (Carrier.stop 228 schedule gridRef17x1154) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 90315 ≤ 227 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 90315 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 226 [15, 32, 49, 66, 83, 99, 102, 103, 105, 107, 110, 113, 117, 118, 119, 120, 125, 126, 127, 129, 130, 131, 138, 140, 144, 145, 147, 150, 153, 154, 155, 162, 166, 167, 168, 169, 171, 172, 176, 177, 179, 180, 181, 184, 185, 187, 191, 195, 199, 202, 203, 207, 212, 213, 214, 215, 218, 225, 226]

theorem transferred : RawEntry witness split 90315 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 90315 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 90315 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=90315) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (90315+i)) 1292 (2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=90315) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 227 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 90315 frame ∧
      Highway (fun i => orbit v (90315+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=227) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x1154
