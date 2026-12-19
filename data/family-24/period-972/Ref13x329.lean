import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x329 213 0xc00d00000000000100200000000100200300000000000100200300000000000100200000100200300000100000000100000100000000000100000000100200000100200300400000000100000000000000000100200300000000100200300400500000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 12272
#last_grid gridRef13x329 runRef13x329

namespace Ref13x329
def rule := Lift.literal 212 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 192, 193, 194, 198, 199, 200, 204, 205, 208, 209, 210]
def split : Second.Split 11 := ⟨6,2,6,2,7,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00d00000000000100200000000100200300000000000100200300000000000100200000100200300000100000000100000100000000000100000000100200000100200300400000000100000000000000000100200300000000100200300400500000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 213 schedule :=
  Lift.checked (k:=212) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 192, 193, 194, 198, 199, 200, 204, 205, 208, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=212) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 192, 193, 194, 198, 199, 200, 204, 205, 208, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 213 schedule 12272 (start 20) gridRef13x329 := runRef13x329

theorem grid : Lift.gate 213 13 20 frame split 65253
    (Carrier.stop 213 schedule gridRef13x329) = true := by decide +kernel

theorem entered : Lift.Entry rule 65253 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-19,41,36⟩ 212 20 65253
    (Carrier.stop 213 schedule gridRef13x329) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 65253 ≤ 212 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 65253 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 153, 154, 158, 159, 160, 161, 162, 164, 165, 170, 173, 174, 176, 177, 178, 180, 182, 183, 185, 189, 192, 193, 194, 198, 199, 200, 204, 205, 208, 209, 210]

theorem transferred : RawEntry witness split 65253 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 65253 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 65253 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=65253) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (65253+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=65253) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 212 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 65253 frame ∧
      Highway (fun i => orbit v (65253+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=212) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x329
