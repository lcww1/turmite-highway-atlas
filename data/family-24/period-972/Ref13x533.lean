import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x533 163 0xc00d00000100000100000000000000100000100000000100000000000000100000100200000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 16 "" 16384 6301
#last_grid gridRef13x533 runRef13x533

namespace Ref13x533
def rule := Lift.literal 162 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 143, 144, 145, 146, 148, 149, 151, 153, 154, 155, 156, 158, 160]
def split : Second.Split 11 := ⟨4,4,5,4,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00d00000100000100000000000000100000100000000100000000000000100000100200000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 143, 144, 145, 146, 148, 149, 151, 153, 154, 155, 156, 158, 160]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=162) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 143, 144, 145, 146, 148, 149, 151, 153, 154, 155, 156, 158, 160]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 6301 (start 16) gridRef13x533 := runRef13x533

theorem grid : Lift.gate 163 13 16 frame split 42307
    (Carrier.stop 163 schedule gridRef13x533) = true := by decide +kernel

theorem entered : Lift.Entry rule 42307 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-12,-18,38,31⟩ 162 16 42307
    (Carrier.stop 163 schedule gridRef13x533) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 42307 ≤ 162 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 42307 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 160 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 143, 144, 145, 146, 148, 149, 151, 153, 154, 155, 156, 158, 160]

theorem transferred : RawEntry witness split 42307 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 42307 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 42307 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=42307) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (42307+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=42307) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 162 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 42307 frame ∧
      Highway (fun i => orbit v (42307+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=162) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x533
