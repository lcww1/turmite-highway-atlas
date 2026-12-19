import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x010 161 0xc00000000100000000100200000100200300400500600000000100200300400000100200000100200300400000000100000000100200300400500600700800900000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 15 "" 16384 2485
#last_grid gridRef13x010 runRef13x010

namespace Ref13x010
def rule := Lift.literal 160 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 127, 128, 130, 131, 136, 139, 144, 145, 152, 155, 156, 158, 159]
def split : Second.Split 11 := ⟨0,0,10,8,9,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-10),.east⟩
def schedule := 0xc00000000100000000100200000100200300400500600000000100200300400000100200000100200300400000000100000000100200300400500600700800900000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 127, 128, 130, 131, 136, 139, 144, 145, 152, 155, 156, 158, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=160) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 127, 128, 130, 131, 136, 139, 144, 145, 152, 155, 156, 158, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 2485 (start 15) gridRef13x010 := runRef13x010

theorem grid : Lift.gate 161 17 15 frame split 28236
    (Carrier.stop 161 schedule gridRef13x010) = true := by decide +kernel

theorem entered : Lift.Entry rule 28236 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-15,35,31⟩ 160 15 28236
    (Carrier.stop 161 schedule gridRef13x010) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 28236 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 28236 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 127, 128, 130, 131, 136, 139, 144, 145, 152, 155, 156, 158, 159]

theorem transferred : RawEntry witness split 28236 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 28236 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 28236 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=28236) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (28236+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=28236) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 28236 frame ∧
      Highway (fun i => orbit v (28236+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x010
