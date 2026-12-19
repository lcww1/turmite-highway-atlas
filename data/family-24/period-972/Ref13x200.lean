import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x200 243 0xc00d00e00000100000000000000000000100200300000000100000000000100200300000100200300000100200000100000100000100000000100200300000000000100200000100000000100200000100000000000100000000100200000000100000000000100000000100200300400500600700000100000000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 26 "" 16384 8580
#last_grid gridRef13x200 runRef13x200

namespace Ref13x200
def rule := Lift.literal 242 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 161, 162, 164, 172, 173, 175, 176, 177, 179, 180, 183, 184, 186, 187, 188, 190, 193, 194, 196, 199, 200, 201, 205, 206, 208, 210, 212, 215, 219, 223, 224, 225, 227, 228, 232, 233, 234, 235, 236, 237, 239]
def split : Second.Split 11 := ⟨7,3,3,1,6,8,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-15),.east⟩
def schedule := 0xc00d00e00000100000000000000000000100200300000000100000000000100200300000100200300000100200000100000100000100000000100200300000000000100200000100000000100200000100000000000100000000100200000000100000000000100000000100200300400500600700000100000000100200300400000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 161, 162, 164, 172, 173, 175, 176, 177, 179, 180, 183, 184, 186, 187, 188, 190, 193, 194, 196, 199, 200, 201, 205, 206, 208, 210, 212, 215, 219, 223, 224, 225, 227, 228, 232, 233, 234, 235, 236, 237, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=242) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 161, 162, 164, 172, 173, 175, 176, 177, 179, 180, 183, 184, 186, 187, 188, 190, 193, 194, 196, 199, 200, 201, 205, 206, 208, 210, 212, 215, 219, 223, 224, 225, 227, 228, 232, 233, 234, 235, 236, 237, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 8580 (start 26) gridRef13x200 := runRef13x200

theorem grid : Lift.gate 243 18 26 frame split 73206
    (Carrier.stop 243 schedule gridRef13x200) = true := by decide +kernel

theorem entered : Lift.Entry rule 73206 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-22,-21,42,42⟩ 242 26 73206
    (Carrier.stop 243 schedule gridRef13x200) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 73206 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 73206 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 161, 162, 164, 172, 173, 175, 176, 177, 179, 180, 183, 184, 186, 187, 188, 190, 193, 194, 196, 199, 200, 201, 205, 206, 208, 210, 212, 215, 219, 223, 224, 225, 227, 228, 232, 233, 234, 235, 236, 237, 239]

theorem transferred : RawEntry witness split 73206 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 73206 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 73206 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=73206) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (73206+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=73206) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 73206 frame ∧
      Highway (fun i => orbit v (73206+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x200
