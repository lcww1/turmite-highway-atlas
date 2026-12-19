import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x007 198 0xc00d00e00000100000100200000100000000100000100000100200300000100000100000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 7034
#last_grid gridRef13x007 runRef13x007

namespace Ref13x007
def rule := Lift.literal 197 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 174, 176, 178, 182, 184, 186, 187, 189, 192, 194]
def split : Second.Split 11 := ⟨8,9,4,0,0,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-12,20),.west⟩
def schedule := 0xc00d00e00000100000100200000100000000100000100000100200300000100000100000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000000100200300400500600700000100000100000100000100000100000000100000100200000000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 198 schedule :=
  Lift.checked (k:=197) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 174, 176, 178, 182, 184, 186, 187, 189, 192, 194]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=197) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 174, 176, 178, 182, 184, 186, 187, 189, 192, 194]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 198 schedule 7034 (start 17) gridRef13x007 := runRef13x007

theorem grid : Lift.gate 198 15 17 frame split 62060
    (Carrier.stop 198 schedule gridRef13x007) = true := by decide +kernel

theorem entered : Lift.Entry rule 62060 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,39,39⟩ 197 17 62060
    (Carrier.stop 198 schedule gridRef13x007) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 62060 ≤ 197 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 62060 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 194 [11, 24, 37, 50, 63, 75, 76, 78, 79, 82, 84, 85, 87, 89, 91, 93, 95, 103, 104, 105, 117, 130, 143, 156, 169, 174, 176, 178, 182, 184, 186, 187, 189, 192, 194]

theorem transferred : RawEntry witness split 62060 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 62060 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 62060 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=62060) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (62060+i)) 972 (-2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=62060) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 197 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 62060 frame ∧
      Highway (fun i => orbit v (62060+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=197) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x007
