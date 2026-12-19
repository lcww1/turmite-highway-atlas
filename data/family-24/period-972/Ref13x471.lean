import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x471 219 0xc00000000000000100200300400500600000000000000100200300000100200000100000100000100200000000000000000000000000100000100200300400500000100000000100200300400500000100000000000100200000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 32 "" 16384 12144
#last_grid gridRef13x471 runRef13x471

namespace Ref13x471
def rule := Lift.literal 218 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 162, 163, 164, 166, 172, 173, 175, 181, 183, 184, 185, 186, 187, 188, 189, 190, 193, 195, 197, 200, 204, 205, 206, 207, 214, 215, 216, 217]
def split : Second.Split 11 := ⟨3,9,3,5,0,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(9,-23),.east⟩
def schedule := 0xc00000000000000100200300400500600000000000000100200300000100200000100000100000100200000000000000000000000000100000100200300400500000100000000100200300400500000100000000000100200000100200000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100000000000000000000000000100000000000100200000100200300400500600700800000100000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 219 schedule :=
  Lift.checked (k:=218) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 162, 163, 164, 166, 172, 173, 175, 181, 183, 184, 185, 186, 187, 188, 189, 190, 193, 195, 197, 200, 204, 205, 206, 207, 214, 215, 216, 217]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=218) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 162, 163, 164, 166, 172, 173, 175, 181, 183, 184, 185, 186, 187, 188, 189, 190, 193, 195, 197, 200, 204, 205, 206, 207, 214, 215, 216, 217]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 219 schedule 12144 (start 32) gridRef13x471 := runRef13x471

theorem grid : Lift.gate 219 16 32 frame split 92914
    (Carrier.stop 219 schedule gridRef13x471) = true := by decide +kernel

theorem entered : Lift.Entry rule 92914 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-28,-27,44,52⟩ 218 32 92914
    (Carrier.stop 219 schedule gridRef13x471) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 92914 ≤ 218 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 92914 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 217 [11, 24, 37, 50, 63, 75, 77, 78, 80, 89, 92, 93, 94, 96, 97, 98, 99, 100, 101, 102, 103, 105, 117, 130, 143, 156, 159, 162, 163, 164, 166, 172, 173, 175, 181, 183, 184, 185, 186, 187, 188, 189, 190, 193, 195, 197, 200, 204, 205, 206, 207, 214, 215, 216, 217]

theorem transferred : RawEntry witness split 92914 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 92914 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 92914 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=92914) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (92914+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=92914) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 218 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 92914 frame ∧
      Highway (fun i => orbit v (92914+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=218) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x471
