import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x165 188 0xf00000100200300000100000000000000100200300000000000000100200000000000100000100200300400500000000000100000000100200300000000000000100200300400000100200300400500000100000000000000100200300400000000000000100000000100000100200300000000000100200000000100000000000100200300000100000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 24 "" 16384 5181
#last_grid gridRef16x165 runRef16x165

namespace Ref16x165
def rule := Lift.literal 187 [14, 30, 46, 62, 78, 94, 95, 96, 98, 102, 103, 104, 106, 107, 110, 111, 112, 116, 118, 119, 121, 122, 123, 124, 129, 130, 131, 132, 134, 140, 145, 146, 147, 148, 152, 153, 155, 156, 157, 163, 165, 166, 167, 170, 171, 172, 173, 177, 178, 179, 180, 182, 186]
def split : Second.Split 14 := ⟨0,11,0,11,1,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,20),.north⟩
def schedule := 0xf00000100200300000100000000000000100200300000000000000100200000000000100000100200300400500000000000100000000100200300000000000000100200300400000100200300400500000100000000000000100200300400000000000000100000000100000100200300000000000100200000000100000000000100200300000100000000000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 188 schedule :=
  Lift.checked (k:=187) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 98, 102, 103, 104, 106, 107, 110, 111, 112, 116, 118, 119, 121, 122, 123, 124, 129, 130, 131, 132, 134, 140, 145, 146, 147, 148, 152, 153, 155, 156, 157, 163, 165, 166, 167, 170, 171, 172, 173, 177, 178, 179, 180, 182, 186]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=187) (rs:=[14, 30, 46, 62, 78, 94, 95, 96, 98, 102, 103, 104, 106, 107, 110, 111, 112, 116, 118, 119, 121, 122, 123, 124, 129, 130, 131, 132, 134, 140, 145, 146, 147, 148, 152, 153, 155, 156, 157, 163, 165, 166, 167, 170, 171, 172, 173, 177, 178, 179, 180, 182, 186]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 188 schedule 5181 (start 24) gridRef16x165 := runRef16x165

theorem grid : Lift.gate 188 13 24 frame split 51325
    (Carrier.stop 188 schedule gridRef16x165) = true := by decide +kernel

theorem entered : Lift.Entry rule 51325 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-10,37,32⟩ 187 24 51325
    (Carrier.stop 188 schedule gridRef16x165) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51325 ≤ 187 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51325 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 186 [14, 30, 46, 62, 78, 94, 95, 96, 98, 102, 103, 104, 106, 107, 110, 111, 112, 116, 118, 119, 121, 122, 123, 124, 129, 130, 131, 132, 134, 140, 145, 146, 147, 148, 152, 153, 155, 156, 157, 163, 165, 166, 167, 170, 171, 172, 173, 177, 178, 179, 180, 182, 186]

theorem transferred : RawEntry witness split 51325 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51325 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51325 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=51325) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51325+i)) 1212 (2,2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=51325) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 187 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51325 frame ∧
      Highway (fun i => orbit v (51325+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=187) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x165
