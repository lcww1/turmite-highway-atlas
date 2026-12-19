import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x212 237 0xc00000000100200000100000100200000100000100200000000000000000000100200000000000000000100200300000000100200000000000100000100200000000100000000000000000000000000000000000100200000100000000100000100000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 14760
#last_grid gridRef13x212 runRef13x212

namespace Ref13x212
def rule := Lift.literal 236 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 168, 169, 171, 173, 175, 176, 178, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 193, 194, 197, 199, 200, 201, 204, 205, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 224, 226, 229, 231, 234, 235]
def split : Second.Split 11 := ⟨7,2,3,1,7,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-17),.east⟩
def schedule := 0xc00000000100200000100000100200000100000100200000000000000000000100200000000000000000100200300000000100200000000000100000100200000000100000000000000000000000000000000000100200000100000000100000100000100000000000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 168, 169, 171, 173, 175, 176, 178, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 193, 194, 197, 199, 200, 201, 204, 205, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 224, 226, 229, 231, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=236) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 168, 169, 171, 173, 175, 176, 178, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 193, 194, 197, 199, 200, 201, 204, 205, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 224, 226, 229, 231, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 14760 (start 29) gridRef13x212 := runRef13x212

theorem grid : Lift.gate 237 19 29 frame split 125638
    (Carrier.stop 237 schedule gridRef13x212) = true := by decide +kernel

theorem entered : Lift.Entry rule 125638 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-24,48,62⟩ 236 29 125638
    (Carrier.stop 237 schedule gridRef13x212) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 125638 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 125638 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 168, 169, 171, 173, 175, 176, 178, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 193, 194, 197, 199, 200, 201, 204, 205, 209, 210, 211, 212, 213, 216, 217, 218, 219, 220, 221, 224, 226, 229, 231, 234, 235]

theorem transferred : RawEntry witness split 125638 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 125638 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 125638 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=125638) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (125638+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=125638) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 125638 frame ∧
      Highway (fun i => orbit v (125638+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x212
