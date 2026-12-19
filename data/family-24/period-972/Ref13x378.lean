import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x378 169 0xc00000000000000000000000000100200000100000100000000000000000000100200000100000100000100000000000100200300000100000000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 4073
#last_grid gridRef13x378 runRef13x378

namespace Ref13x378
def rule := Lift.literal 168 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 131, 133, 137, 138, 139, 141, 143, 145, 148, 149, 150, 151, 152, 153, 155, 157, 160, 161, 162, 163, 164, 165, 166, 167]
def split : Second.Split 11 := ⟨5,8,5,3,1,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00000000000000000000000000100200000100000100000000000000000000100200000100000100000100000000000100200300000100000000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 131, 133, 137, 138, 139, 141, 143, 145, 148, 149, 150, 151, 152, 153, 155, 157, 160, 161, 162, 163, 164, 165, 166, 167]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=168) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 131, 133, 137, 138, 139, 141, 143, 145, 148, 149, 150, 151, 152, 153, 155, 157, 160, 161, 162, 163, 164, 165, 166, 167]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 4073 (start 15) gridRef13x378 := runRef13x378

theorem grid : Lift.gate 169 13 15 frame split 29207
    (Carrier.stop 169 schedule gridRef13x378) = true := by decide +kernel

theorem entered : Lift.Entry rule 29207 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-18,29,30⟩ 168 15 29207
    (Carrier.stop 169 schedule gridRef13x378) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29207 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29207 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 167 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 131, 133, 137, 138, 139, 141, 143, 145, 148, 149, 150, 151, 152, 153, 155, 157, 160, 161, 162, 163, 164, 165, 166, 167]

theorem transferred : RawEntry witness split 29207 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29207 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29207 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=29207) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29207+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=29207) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29207 frame ∧
      Highway (fun i => orbit v (29207+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x378
