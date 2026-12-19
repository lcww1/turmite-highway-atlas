import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x134 184 0xc00d00e00f00000100200000100200000000100200000000000000100000100200300000100000100000100200300000100000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000100200000000100000100000100200300000100000100000000100200000100200300400000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 2904
#last_grid gridRef13x134 runRef13x134

namespace Ref13x134
def rule := Lift.literal 183 [11, 24, 37, 50, 63, 75, 76, 81, 84, 85, 87, 89, 93, 95, 97, 98, 101, 102, 103, 104, 117, 130, 143, 150, 152, 156, 158, 160, 164, 166, 167, 168, 169, 172, 173, 176, 179]
def split : Second.Split 11 := ⟨7,8,9,1,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-5,-10),.south⟩
def schedule := 0xc00d00e00f00000100200000100200000000100200000000000000100000100200300000100000100000100200300000100000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000000000100200000000100000100000100200300000100000100000000100200000100200300400000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[11, 24, 37, 50, 63, 75, 76, 81, 84, 85, 87, 89, 93, 95, 97, 98, 101, 102, 103, 104, 117, 130, 143, 150, 152, 156, 158, 160, 164, 166, 167, 168, 169, 172, 173, 176, 179]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=183) (rs:=[11, 24, 37, 50, 63, 75, 76, 81, 84, 85, 87, 89, 93, 95, 97, 98, 101, 102, 103, 104, 117, 130, 143, 150, 152, 156, 158, 160, 164, 166, 167, 168, 169, 172, 173, 176, 179]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 2904 (start 17) gridRef13x134 := runRef13x134

theorem grid : Lift.gate 184 13 17 frame split 29049
    (Carrier.stop 184 schedule gridRef13x134) = true := by decide +kernel

theorem entered : Lift.Entry rule 29049 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-11,26,32⟩ 183 17 29049
    (Carrier.stop 184 schedule gridRef13x134) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29049 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29049 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 179 [11, 24, 37, 50, 63, 75, 76, 81, 84, 85, 87, 89, 93, 95, 97, 98, 101, 102, 103, 104, 117, 130, 143, 150, 152, 156, 158, 160, 164, 166, 167, 168, 169, 172, 173, 176, 179]

theorem transferred : RawEntry witness split 29049 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29049 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29049 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=29049) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29049+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=29049) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29049 frame ∧
      Highway (fun i => orbit v (29049+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x134
