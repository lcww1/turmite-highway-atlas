import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x068 248 0xc00000000000000000000000100200300400000100200300000000100000100000100200000100000100200300400000000000000000100000000000000000000000000100200300000000000000000000000100200000000100200000100200300000100000000100200000000000000100000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 29 "" 16384 13248
#last_grid gridRef13x068 runRef13x068

namespace Ref13x068
def rule := Lift.literal 247 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 171, 173, 174, 175, 176, 179, 180, 182, 186, 189, 190, 193, 194, 195, 196, 197, 198, 199, 203, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 221, 223, 226, 228, 230, 231, 235, 240, 241, 242, 243, 244, 245, 246]
def split : Second.Split 11 := ⟨8,4,3,0,5,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-17),.east⟩
def schedule := 0xc00000000000000000000000100200300400000100200300000000100000100000100200000100000100200300400000000000000000100000000000000000000000000100200300000000000000000000000100200000000100200000100200300000100000000100200000000000000100000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 248 schedule :=
  Lift.checked (k:=247) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 171, 173, 174, 175, 176, 179, 180, 182, 186, 189, 190, 193, 194, 195, 196, 197, 198, 199, 203, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 221, 223, 226, 228, 230, 231, 235, 240, 241, 242, 243, 244, 245, 246]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=247) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 171, 173, 174, 175, 176, 179, 180, 182, 186, 189, 190, 193, 194, 195, 196, 197, 198, 199, 203, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 221, 223, 226, 228, 230, 231, 235, 240, 241, 242, 243, 244, 245, 246]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 248 schedule 13248 (start 29) gridRef13x068 := runRef13x068

theorem grid : Lift.gate 248 20 29 frame split 118178
    (Carrier.stop 248 schedule gridRef13x068) = true := by decide +kernel

theorem entered : Lift.Entry rule 118178 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-25,46,57⟩ 247 29 118178
    (Carrier.stop 248 schedule gridRef13x068) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 118178 ≤ 247 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 118178 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 246 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 168, 171, 173, 174, 175, 176, 179, 180, 182, 186, 189, 190, 193, 194, 195, 196, 197, 198, 199, 203, 204, 205, 206, 207, 208, 209, 210, 212, 213, 214, 215, 216, 221, 223, 226, 228, 230, 231, 235, 240, 241, 242, 243, 244, 245, 246]

theorem transferred : RawEntry witness split 118178 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 118178 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 118178 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=118178) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (118178+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=118178) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 247 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 118178 frame ∧
      Highway (fun i => orbit v (118178+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=247) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x068
