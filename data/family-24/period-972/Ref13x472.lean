import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x472 185 0xc00000100200000000000000000000000000000100000000100000000000100200000000000000100200000100200000000000000000100200000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 7258
#last_grid gridRef13x472 runRef13x472

namespace Ref13x472
def rule := Lift.literal 184 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 149, 150, 151, 152, 153, 156, 159, 160, 161, 162, 165, 166, 167, 169, 170, 172, 173, 174, 175, 176, 177, 178, 179, 180, 183]
def split : Second.Split 11 := ⟨5,0,7,3,9,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00000100200000000000000000000000000000100000000100000000000100200000000000000100200000100200000000000000000100200000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 185 schedule :=
  Lift.checked (k:=184) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 149, 150, 151, 152, 153, 156, 159, 160, 161, 162, 165, 166, 167, 169, 170, 172, 173, 174, 175, 176, 177, 178, 179, 180, 183]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=184) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 149, 150, 151, 152, 153, 156, 159, 160, 161, 162, 165, 166, 167, 169, 170, 172, 173, 174, 175, 176, 177, 178, 179, 180, 183]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 185 schedule 7258 (start 17) gridRef13x472 := runRef13x472

theorem grid : Lift.gate 185 13 17 frame split 45741
    (Carrier.stop 185 schedule gridRef13x472) = true := by decide +kernel

theorem entered : Lift.Entry rule 45741 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,35,34⟩ 184 17 45741
    (Carrier.stop 185 schedule gridRef13x472) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45741 ≤ 184 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45741 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 183 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 149, 150, 151, 152, 153, 156, 159, 160, 161, 162, 165, 166, 167, 169, 170, 172, 173, 174, 175, 176, 177, 178, 179, 180, 183]

theorem transferred : RawEntry witness split 45741 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45741 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45741 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=45741) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45741+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=45741) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 184 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45741 frame ∧
      Highway (fun i => orbit v (45741+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=184) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x472
