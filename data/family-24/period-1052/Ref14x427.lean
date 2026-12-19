import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x427 166 0xd00e00f00000000000100000000100200300400500600700800000000000100200300000100000000000100000100200300000000100200300000000000100000100000000100200300400500600000000000100000100200300000100200300400500000000100000100200000000000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 3217
#last_grid gridRef14x427 runRef14x427

namespace Ref14x427
def rule := Lift.literal 165 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 92, 93, 96, 98, 99, 105, 109, 111, 112, 113, 120, 121, 123, 125, 126, 127, 131, 132, 136, 138, 139, 140, 142, 146, 147, 148, 157, 158, 160, 161, 162]
def split : Second.Split 12 := ⟨2,10,11,7,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-6),.east⟩
def schedule := 0xd00e00f00000000000100000000100200300400500600700800000000000100200300000100000000000100000100200300000000100200300000000000100000100000000100200300400500600000000000100000100200300000100200300400500000000100000100200000000000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 92, 93, 96, 98, 99, 105, 109, 111, 112, 113, 120, 121, 123, 125, 126, 127, 131, 132, 136, 138, 139, 140, 142, 146, 147, 148, 157, 158, 160, 161, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=165) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 92, 93, 96, 98, 99, 105, 109, 111, 112, 113, 120, 121, 123, 125, 126, 127, 131, 132, 136, 138, 139, 140, 142, 146, 147, 148, 157, 158, 160, 161, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 3217 (start 17) gridRef14x427 := runRef14x427

theorem grid : Lift.gate 166 22 17 frame split 35144
    (Carrier.stop 166 schedule gridRef14x427) = true := by decide +kernel

theorem entered : Lift.Entry rule 35144 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-16,33,30⟩ 165 17 35144
    (Carrier.stop 166 schedule gridRef14x427) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35144 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35144 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 162 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 92, 93, 96, 98, 99, 105, 109, 111, 112, 113, 120, 121, 123, 125, 126, 127, 131, 132, 136, 138, 139, 140, 142, 146, 147, 148, 157, 158, 160, 161, 162]

theorem transferred : RawEntry witness split 35144 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35144 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35144 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=35144) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35144+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=35144) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35144 frame ∧
      Highway (fun i => orbit v (35144+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x427
