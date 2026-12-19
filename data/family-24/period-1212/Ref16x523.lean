import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x523 189 0xf01001100000000000100200300400000100200300000000000100000100000100200000000100200300000100200300000100000000000000000100000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 12 "" 16384 1884
#last_grid gridRef16x523 runRef16x523

namespace Ref16x523
def rule := Lift.literal 188 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 150, 151, 152, 153, 154, 156, 160, 164, 165, 168, 170, 172, 173, 174, 178, 183, 184, 185]
def split : Second.Split 14 := ⟨9,4,1,2,8,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xf01001100000000000100200300400000100200300000000000100000100000100200000000100200300000100200300000100000000000000000100000000100200300000100200000100200000000000100000000000100000100000100200300400500600000100000000100200000000100200000100200000100000000100000000100200300400500000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 150, 151, 152, 153, 154, 156, 160, 164, 165, 168, 170, 172, 173, 174, 178, 183, 184, 185]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=188) (rs:=[14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 150, 151, 152, 153, 154, 156, 160, 164, 165, 168, 170, 172, 173, 174, 178, 183, 184, 185]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 1884 (start 12) gridRef16x523 := runRef16x523

theorem grid : Lift.gate 189 19 12 frame split 27522
    (Carrier.stop 189 schedule gridRef16x523) = true := by decide +kernel

theorem entered : Lift.Entry rule 27522 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-16,31,26⟩ 188 12 27522
    (Carrier.stop 189 schedule gridRef16x523) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27522 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27522 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 185 [14, 30, 46, 62, 78, 93, 94, 95, 101, 102, 104, 105, 107, 110, 113, 114, 117, 118, 120, 127, 129, 131, 132, 133, 135, 136, 137, 140, 143, 147, 148, 150, 151, 152, 153, 154, 156, 160, 164, 165, 168, 170, 172, 173, 174, 178, 183, 184, 185]

theorem transferred : RawEntry witness split 27522 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27522 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27522 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=27522) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27522+i)) 1212 (2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=27522) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27522 frame ∧
      Highway (fun i => orbit v (27522+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x523
