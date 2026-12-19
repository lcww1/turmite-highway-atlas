import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x048 208 0xc00d00000000000000100200300000100000000000100200300000100200300400500600000100000000100200000100000000100200300400500000100200000000100200300000000100000000000100000000000100200000100000000100000100200300400500000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 4741
#last_grid gridRef13x048 runRef13x048

namespace Ref13x048
def rule := Lift.literal 207 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 130, 137, 143, 145, 146, 148, 151, 152, 153, 155, 156, 157, 159, 160, 164, 165, 168, 174, 175, 177, 180, 181, 183, 190, 194, 195, 196, 198, 202, 203, 204, 205]
def split : Second.Split 11 := ⟨0,4,0,8,5,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-8),.east⟩
def schedule := 0xc00d00000000000000100200300000100000000000100200300000100200300400500600000100000000100200000100000000100200300400500000100200000000100200300000000100000000000100000000000100200000100000000100000100200300400500000100200300400500600000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 208 schedule :=
  Lift.checked (k:=207) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 130, 137, 143, 145, 146, 148, 151, 152, 153, 155, 156, 157, 159, 160, 164, 165, 168, 174, 175, 177, 180, 181, 183, 190, 194, 195, 196, 198, 202, 203, 204, 205]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=207) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 130, 137, 143, 145, 146, 148, 151, 152, 153, 155, 156, 157, 159, 160, 164, 165, 168, 174, 175, 177, 180, 181, 183, 190, 194, 195, 196, 198, 202, 203, 204, 205]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 208 schedule 4741 (start 12) gridRef13x048 := runRef13x048

theorem grid : Lift.gate 208 21 12 frame split 45280
    (Carrier.stop 208 schedule gridRef13x048) = true := by decide +kernel

theorem entered : Lift.Entry rule 45280 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-17,30,43⟩ 207 12 45280
    (Carrier.stop 208 schedule gridRef13x048) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 45280 ≤ 207 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 45280 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 205 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 130, 137, 143, 145, 146, 148, 151, 152, 153, 155, 156, 157, 159, 160, 164, 165, 168, 174, 175, 177, 180, 181, 183, 190, 194, 195, 196, 198, 202, 203, 204, 205]

theorem transferred : RawEntry witness split 45280 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 45280 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 45280 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=45280) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (45280+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=45280) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 207 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 45280 frame ∧
      Highway (fun i => orbit v (45280+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=207) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x048
