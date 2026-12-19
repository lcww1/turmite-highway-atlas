import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x313 174 0xc00d00000100200000000000000100200000100000100000000000100000000000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 2246
#last_grid gridRef13x313 runRef13x313

namespace Ref13x313
def rule := Lift.literal 173 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 152, 153, 154, 156, 157, 158, 160, 162, 165, 166, 167, 168, 171]
def split : Second.Split 11 := ⟨6,3,10,2,6,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xc00d00000100200000000000000100200000100000100000000000100000000000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100000000100000000000100200300400000100200000100200300000100000100000000100200000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 174 schedule :=
  Lift.checked (k:=173) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 152, 153, 154, 156, 157, 158, 160, 162, 165, 166, 167, 168, 171]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=173) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 152, 153, 154, 156, 157, 158, 160, 162, 165, 166, 167, 168, 171]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 174 schedule 2246 (start 12) gridRef13x313 := runRef13x313

theorem grid : Lift.gate 174 24 12 frame split 26602
    (Carrier.stop 174 schedule gridRef13x313) = true := by decide +kernel

theorem entered : Lift.Entry rule 26602 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-17,31,31⟩ 173 12 26602
    (Carrier.stop 174 schedule gridRef13x313) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 26602 ≤ 173 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 26602 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 171 [11, 24, 37, 50, 63, 75, 76, 77, 80, 81, 83, 85, 89, 92, 97, 98, 99, 101, 102, 104, 105, 117, 130, 143, 152, 153, 154, 156, 157, 158, 160, 162, 165, 166, 167, 168, 171]

theorem transferred : RawEntry witness split 26602 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 26602 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 26602 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=26602) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (26602+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=26602) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 173 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 26602 frame ∧
      Highway (fun i => orbit v (26602+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=173) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x313
