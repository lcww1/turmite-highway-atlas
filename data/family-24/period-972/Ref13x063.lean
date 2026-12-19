import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x063 212 0xc00000000100000100200300400000000000000100000000000000100000000100000100000100200300400500000000100000100000000100200000000000000100000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 30 "" 16384 11235
#last_grid gridRef13x063 runRef13x063

namespace Ref13x063
def rule := Lift.literal 211 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 169, 170, 171, 172, 175, 176, 178, 180, 181, 187, 189, 191, 192, 194, 195, 196, 197, 199, 200, 201, 202, 207, 209, 210]
def split : Second.Split 11 := ⟨8,4,8,0,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-16),.east⟩
def schedule := 0xc00000000100000100200300400000000000000100000000000000100000000100000100000100200300400500000000100000100000000100200000000000000100000100200300400500600700800900a00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 212 schedule :=
  Lift.checked (k:=211) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 169, 170, 171, 172, 175, 176, 178, 180, 181, 187, 189, 191, 192, 194, 195, 196, 197, 199, 200, 201, 202, 207, 209, 210]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=211) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 169, 170, 171, 172, 175, 176, 178, 180, 181, 187, 189, 191, 192, 194, 195, 196, 197, 199, 200, 201, 202, 207, 209, 210]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 212 schedule 11235 (start 30) gridRef13x063 := runRef13x063

theorem grid : Lift.gate 212 24 30 frame split 102796
    (Carrier.stop 212 schedule gridRef13x063) = true := by decide +kernel

theorem entered : Lift.Entry rule 102796 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-26,-28,46,54⟩ 211 30 102796
    (Carrier.stop 212 schedule gridRef13x063) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 102796 ≤ 211 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 102796 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 210 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 156, 167, 169, 170, 171, 172, 175, 176, 178, 180, 181, 187, 189, 191, 192, 194, 195, 196, 197, 199, 200, 201, 202, 207, 209, 210]

theorem transferred : RawEntry witness split 102796 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 102796 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 102796 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=102796) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (102796+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=102796) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 211 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 102796 frame ∧
      Highway (fun i => orbit v (102796+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=211) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x063
