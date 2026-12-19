import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x056 235 0xc00000000000000100000000000100000100000100200300400500000000000000000100000000000000000000000000100200300000000000000000000000100200000000100200000100200300000100000000100200000000000000100000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 13410
#last_grid gridRef13x056 runRef13x056

namespace Ref13x056
def rule := Lift.literal 234 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 171, 173, 174, 175, 176, 179, 180, 182, 186, 189, 190, 193, 194, 195, 196, 197, 198, 199, 203, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 222, 224, 226, 227, 228, 230, 231, 232, 233]
def split : Second.Split 11 := ⟨8,5,3,0,4,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-17),.east⟩
def schedule := 0xc00000000000000100000000000100000100000100200300400500000000000000000100000000000000000000000000100200300000000000000000000000100200000000100200000100200300000100000000100200000000000000100000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 235 schedule :=
  Lift.checked (k:=234) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 171, 173, 174, 175, 176, 179, 180, 182, 186, 189, 190, 193, 194, 195, 196, 197, 198, 199, 203, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 222, 224, 226, 227, 228, 230, 231, 232, 233]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=234) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 171, 173, 174, 175, 176, 179, 180, 182, 186, 189, 190, 193, 194, 195, 196, 197, 198, 199, 203, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 222, 224, 226, 227, 228, 230, 231, 232, 233]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 235 schedule 13410 (start 29) gridRef13x056 := runRef13x056

theorem grid : Lift.gate 235 19 29 frame split 118010
    (Carrier.stop 235 schedule gridRef13x056) = true := by decide +kernel

theorem entered : Lift.Entry rule 118010 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-24,46,56⟩ 234 29 118010
    (Carrier.stop 235 schedule gridRef13x056) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 118010 ≤ 234 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 118010 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 233 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 171, 173, 174, 175, 176, 179, 180, 182, 186, 189, 190, 193, 194, 195, 196, 197, 198, 199, 203, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 222, 224, 226, 227, 228, 230, 231, 232, 233]

theorem transferred : RawEntry witness split 118010 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 118010 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 118010 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=118010) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (118010+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=118010) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 234 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 118010 frame ∧
      Highway (fun i => orbit v (118010+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=234) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x056
