import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x003 169 0xc00d00e00f00000100000100200300000000100200000100000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 3833
#last_grid gridRef13x003 runRef13x003

namespace Ref13x003
def rule := Lift.literal 168 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 151, 152, 154, 157, 158, 162, 164]
def split : Second.Split 11 := ⟨8,9,8,0,0,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,-12),.east⟩
def schedule := 0xc00d00e00f00000100000100200300000000100200000100000000100200300400500600700000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100200300400500600000000000000100000100200000100000000100200300400500000000100000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 151, 152, 154, 157, 158, 162, 164]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=168) (rs:=[11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 151, 152, 154, 157, 158, 162, 164]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 3833 (start 17) gridRef13x003 := runRef13x003

theorem grid : Lift.gate 169 16 17 frame split 38268
    (Carrier.stop 169 schedule gridRef13x003) = true := by decide +kernel

theorem entered : Lift.Entry rule 38268 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-16,32,37⟩ 168 17 38268
    (Carrier.stop 169 schedule gridRef13x003) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38268 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38268 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 164 [11, 24, 37, 50, 63, 75, 77, 78, 84, 85, 87, 90, 92, 93, 94, 95, 102, 104, 117, 130, 143, 151, 152, 154, 157, 158, 162, 164]

theorem transferred : RawEntry witness split 38268 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38268 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38268 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38268) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38268+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38268) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38268 frame ∧
      Highway (fun i => orbit v (38268+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x003
