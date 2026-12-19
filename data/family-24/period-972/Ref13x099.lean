import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x099 242 0xc00d00000000100000000000100200300400000100000000100200000100200300400000100200000100200300000100000000000100200000100000000000100200300000100200300000000100000000000000100000100000100200000100000000000000100200000100200000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 24 "" 16384 9023
#last_grid gridRef13x099 runRef13x099

namespace Ref13x099
def rule := Lift.literal 241 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 171, 174, 175, 176, 177, 179, 182, 184, 186, 187, 188, 189, 191, 192, 196, 200, 201, 202, 204, 207, 208, 209, 211, 215, 218, 223, 226, 227, 229, 234, 235, 236, 238, 239]
def split : Second.Split 11 := ⟨8,1,8,0,8,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(20,-18),.east⟩
def schedule := 0xc00d00000000100000000000100200300400000100000000100200000100200300400000100200000100200300000100000000000100200000100000000000100200300000100200300000000100000000000000100000100000100200000100000000000000100200000100200000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 171, 174, 175, 176, 177, 179, 182, 184, 186, 187, 188, 189, 191, 192, 196, 200, 201, 202, 204, 207, 208, 209, 211, 215, 218, 223, 226, 227, 229, 234, 235, 236, 238, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=241) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 171, 174, 175, 176, 177, 179, 182, 184, 186, 187, 188, 189, 191, 192, 196, 200, 201, 202, 204, 207, 208, 209, 211, 215, 218, 223, 226, 227, 229, 234, 235, 236, 238, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 9023 (start 24) gridRef13x099 := runRef13x099

theorem grid : Lift.gate 242 15 24 frame split 81392
    (Carrier.stop 242 schedule gridRef13x099) = true := by decide +kernel

theorem entered : Lift.Entry rule 81392 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-21,42,48⟩ 241 24 81392
    (Carrier.stop 242 schedule gridRef13x099) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 81392 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 81392 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 166, 167, 168, 171, 174, 175, 176, 177, 179, 182, 184, 186, 187, 188, 189, 191, 192, 196, 200, 201, 202, 204, 207, 208, 209, 211, 215, 218, 223, 226, 227, 229, 234, 235, 236, 238, 239]

theorem transferred : RawEntry witness split 81392 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 81392 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 81392 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=81392) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (81392+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=81392) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 81392 frame ∧
      Highway (fun i => orbit v (81392+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x099
