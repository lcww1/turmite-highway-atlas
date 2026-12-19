import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x131 237 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00000100000000000100200300400500000000100000000000000000100000000100200000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000100200300400500000000100000000000000000100000000100200000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 30 "" 16384 10702
#last_grid gridRef13x131 runRef13x131

namespace Ref13x131
def rule := Lift.literal 236 [11, 24, 37, 50, 63, 76, 77, 78, 82, 85, 86, 88, 89, 90, 91, 92, 94, 95, 101, 102, 103, 105, 117, 130, 143, 156, 169, 182, 183, 184, 188, 191, 192, 194, 195, 196, 197, 198, 200, 201, 207, 208, 209, 211, 223]
def split : Second.Split 11 := ⟨1,0,11,7,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-26),.south⟩
def schedule := 0xc00d00e00f01001101201301401501601701800000100200300400500600700800900a00b00000100000000000100200300400500000000100000000000000000100000000100200000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000100200300400500000000100000000000000000100000000100200000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[11, 24, 37, 50, 63, 76, 77, 78, 82, 85, 86, 88, 89, 90, 91, 92, 94, 95, 101, 102, 103, 105, 117, 130, 143, 156, 169, 182, 183, 184, 188, 191, 192, 194, 195, 196, 197, 198, 200, 201, 207, 208, 209, 211, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=236) (rs:=[11, 24, 37, 50, 63, 76, 77, 78, 82, 85, 86, 88, 89, 90, 91, 92, 94, 95, 101, 102, 103, 105, 117, 130, 143, 156, 169, 182, 183, 184, 188, 191, 192, 194, 195, 196, 197, 198, 200, 201, 207, 208, 209, 211, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 10702 (start 30) gridRef13x131 := runRef13x131

theorem grid : Lift.gate 237 13 30 frame split 90321
    (Carrier.stop 237 schedule gridRef13x131) = true := by decide +kernel

theorem entered : Lift.Entry rule 90321 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-27,48,55⟩ 236 30 90321
    (Carrier.stop 237 schedule gridRef13x131) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 90321 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 90321 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 77, 78, 82, 85, 86, 88, 89, 90, 91, 92, 94, 95, 101, 102, 103, 105]

theorem transferred : RawEntry witness split 90321 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 90321 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 90321 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=90321) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (90321+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=90321) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 90321 frame ∧
      Highway (fun i => orbit v (90321+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x131
