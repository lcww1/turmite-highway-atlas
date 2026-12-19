import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x101 225 0xc00d00e00000000000100200000100200000000100200000000000000100000000100200000000100000100000000000100200300400000000000000000100000100000000000000000100000000000000100200300000100200000000100000100200000000100200300400000000000100000000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 25 "" 16384 15094
#last_grid gridRef13x101 runRef13x101

namespace Ref13x101
def rule := Lift.literal 224 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 148, 150, 151, 152, 157, 158, 161, 163, 164, 167, 171, 172, 173, 174, 176, 177, 178, 179, 180, 182, 184, 185, 186, 187, 188, 193, 194, 195, 197, 199, 200, 203, 204, 206, 207, 208, 209, 212, 213, 216, 219, 220, 221]
def split : Second.Split 11 := ⟨8,1,6,0,8,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-20),.south⟩
def schedule := 0xc00d00e00000000000100200000100200000000100200000000000000100000000100200000000100000100000000000100200300400000000000000000100000100000000000000000100000000000000100200300000100200000000100000100200000000100200300400000000000100000000000100200000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 225 schedule :=
  Lift.checked (k:=224) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 148, 150, 151, 152, 157, 158, 161, 163, 164, 167, 171, 172, 173, 174, 176, 177, 178, 179, 180, 182, 184, 185, 186, 187, 188, 193, 194, 195, 197, 199, 200, 203, 204, 206, 207, 208, 209, 212, 213, 216, 219, 220, 221]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=224) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 148, 150, 151, 152, 157, 158, 161, 163, 164, 167, 171, 172, 173, 174, 176, 177, 178, 179, 180, 182, 184, 185, 186, 187, 188, 193, 194, 195, 197, 199, 200, 203, 204, 206, 207, 208, 209, 212, 213, 216, 219, 220, 221]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 225 schedule 15094 (start 25) gridRef13x101 := runRef13x101

theorem grid : Lift.gate 225 13 25 frame split 85073
    (Carrier.stop 225 schedule gridRef13x101) = true := by decide +kernel

theorem entered : Lift.Entry rule 85073 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-21,52,40⟩ 224 25 85073
    (Carrier.stop 225 schedule gridRef13x101) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 85073 ≤ 224 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 85073 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 221 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 146, 147, 148, 150, 151, 152, 157, 158, 161, 163, 164, 167, 171, 172, 173, 174, 176, 177, 178, 179, 180, 182, 184, 185, 186, 187, 188, 193, 194, 195, 197, 199, 200, 203, 204, 206, 207, 208, 209, 212, 213, 216, 219, 220, 221]

theorem transferred : RawEntry witness split 85073 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 85073 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 85073 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=85073) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (85073+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=85073) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 224 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 85073 frame ∧
      Highway (fun i => orbit v (85073+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=224) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x101
