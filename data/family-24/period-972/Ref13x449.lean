import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x449 201 0xc00d00e00000000000100000000000000100000100000000000000000000100200000000100000000100200300000100200300000100200300400500000100200300000000100000000000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 8464
#last_grid gridRef13x449 runRef13x449

namespace Ref13x449
def rule := Lift.literal 200 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 152, 153, 155, 156, 160, 166, 170, 174, 175, 177, 178, 181, 182, 183, 184, 185, 186, 188, 190, 191, 192, 193, 195, 196, 197]
def split : Second.Split 11 := ⟨5,2,6,3,7,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xc00d00e00000000000100000000000000100000100000000000000000000100200000000100000000100200300000100200300000100200300400500000100200300000000100000000000100200300000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 152, 153, 155, 156, 160, 166, 170, 174, 175, 177, 178, 181, 182, 183, 184, 185, 186, 188, 190, 191, 192, 193, 195, 196, 197]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=200) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 152, 153, 155, 156, 160, 166, 170, 174, 175, 177, 178, 181, 182, 183, 184, 185, 186, 188, 190, 191, 192, 193, 195, 196, 197]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 8464 (start 17) gridRef13x449 := runRef13x449

theorem grid : Lift.gate 201 13 17 frame split 49381
    (Carrier.stop 201 schedule gridRef13x449) = true := by decide +kernel

theorem entered : Lift.Entry rule 49381 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,33,34⟩ 200 17 49381
    (Carrier.stop 201 schedule gridRef13x449) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 49381 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 49381 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 197 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 151, 152, 153, 155, 156, 160, 166, 170, 174, 175, 177, 178, 181, 182, 183, 184, 185, 186, 188, 190, 191, 192, 193, 195, 196, 197]

theorem transferred : RawEntry witness split 49381 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 49381 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 49381 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=49381) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (49381+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=49381) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 49381 frame ∧
      Highway (fun i => orbit v (49381+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x449
