import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x090 184 0xc00000100200000000000000100000000100000000100000100000100000100000000000100200000000000000000000000100200300400000000000100200000100200000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 6983
#last_grid gridRef13x090 runRef13x090

namespace Ref13x090
def rule := Lift.literal 183 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 144, 145, 146, 151, 152, 153, 154, 155, 156, 157, 160, 161, 162, 164, 166, 168, 170, 171, 173, 174, 176, 177, 178, 179, 182]
def split : Second.Split 11 := ⟨8,2,5,0,7,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xc00000100200000000000000100000000100000000100000100000100000100000000000100200000000000000000000000100200300400000000000100200000100200000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 184 schedule :=
  Lift.checked (k:=183) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 144, 145, 146, 151, 152, 153, 154, 155, 156, 157, 160, 161, 162, 164, 166, 168, 170, 171, 173, 174, 176, 177, 178, 179, 182]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=183) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 144, 145, 146, 151, 152, 153, 154, 155, 156, 157, 160, 161, 162, 164, 166, 168, 170, 171, 173, 174, 176, 177, 178, 179, 182]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 184 schedule 6983 (start 17) gridRef13x090 := runRef13x090

theorem grid : Lift.gate 184 14 17 frame split 45219
    (Carrier.stop 184 schedule gridRef13x090) = true := by decide +kernel

theorem entered : Lift.Entry rule 45219 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,33,34⟩ 183 17 45219
    (Carrier.stop 184 schedule gridRef13x090) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45219 ≤ 183 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45219 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 182 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 141, 144, 145, 146, 151, 152, 153, 154, 155, 156, 157, 160, 161, 162, 164, 166, 168, 170, 171, 173, 174, 176, 177, 178, 179, 182]

theorem transferred : RawEntry witness split 45219 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45219 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45219 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=45219) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45219+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=45219) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 183 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45219 frame ∧
      Highway (fun i => orbit v (45219+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=183) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x090
