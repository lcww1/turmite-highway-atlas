import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x508 189 0xd00e00000000000100000000000000100200300000100000100000000100000100000100000100000100200000100200300400000000100000100000000000000000100000100000000100200300400500600700800900000000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 14 "" 16384 3722
#last_grid gridRef14x508 runRef14x508

namespace Ref14x508
def rule := Lift.literal 188 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 140, 141, 143, 145, 146, 147, 148, 149, 151, 153, 154, 159, 162, 164, 166, 168, 170, 171, 173, 175, 179, 180, 181, 182, 184, 185, 186]
def split : Second.Split 12 := ⟨3,6,1,6,4,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-19),.east⟩
def schedule := 0xd00e00000000000100000000000000100200300000100000100000000100000100000100000100000100200000100200300400000000100000100000000000000000100000100000000100200300400500600700800900000000000000000000000000100200300000000000000000000100200000100000000000000000000000100200000100000000100000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 140, 141, 143, 145, 146, 147, 148, 149, 151, 153, 154, 159, 162, 164, 166, 168, 170, 171, 173, 175, 179, 180, 181, 182, 184, 185, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=188) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 140, 141, 143, 145, 146, 147, 148, 149, 151, 153, 154, 159, 162, 164, 166, 168, 170, 171, 173, 175, 179, 180, 181, 182, 184, 185, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 3722 (start 14) gridRef14x508 := runRef14x508

theorem grid : Lift.gate 189 15 14 frame split 31722
    (Carrier.stop 189 schedule gridRef14x508) = true := by decide +kernel

theorem entered : Lift.Entry rule 31722 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-22,32,29⟩ 188 14 31722
    (Carrier.stop 189 schedule gridRef14x508) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 31722 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 31722 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 97, 98, 100, 103, 104, 105, 106, 107, 108, 109, 111, 114, 115, 116, 117, 118, 119, 123, 124, 125, 126, 127, 128, 129, 130, 140, 141, 143, 145, 146, 147, 148, 149, 151, 153, 154, 159, 162, 164, 166, 168, 170, 171, 173, 175, 179, 180, 181, 182, 184, 185, 186]

theorem transferred : RawEntry witness split 31722 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 31722 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 31722 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31722) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (31722+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=31722) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 31722 frame ∧
      Highway (fun i => orbit v (31722+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x508
