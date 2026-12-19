import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x287 179 0xd00000000100200000000100000000000100200000100000100000000000100000000000000000000100200300000000000000000100200300000100200300000000000100200000000000000100200000100200300400500600700000000000100200000100200000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 3318
#last_grid gridRef14x287 runRef14x287

namespace Ref14x287
def rule := Lift.literal 178 [12, 26, 40, 54, 68, 81, 82, 83, 87, 88, 91, 92, 93, 95, 96, 97, 98, 99, 104, 109, 112, 115, 116, 117, 125, 128, 129, 130, 131, 134, 135, 136, 140, 144, 145, 146, 147, 148, 152, 153, 154, 155, 156, 157, 159, 160, 161, 163, 165, 168, 169, 170, 172, 173, 176, 177]
def split : Second.Split 12 := ⟨7,10,11,2,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-5),.east⟩
def schedule := 0xd00000000100200000000100000000000100200000100000100000000000100000000000000000000100200300000000000000000100200300000100200300000000000100200000000000000100200000100200300400500600700000000000100200000100200000100200300400000100200300400000000000000000100000000000100200000000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 88, 91, 92, 93, 95, 96, 97, 98, 99, 104, 109, 112, 115, 116, 117, 125, 128, 129, 130, 131, 134, 135, 136, 140, 144, 145, 146, 147, 148, 152, 153, 154, 155, 156, 157, 159, 160, 161, 163, 165, 168, 169, 170, 172, 173, 176, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=178) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 88, 91, 92, 93, 95, 96, 97, 98, 99, 104, 109, 112, 115, 116, 117, 125, 128, 129, 130, 131, 134, 135, 136, 140, 144, 145, 146, 147, 148, 152, 153, 154, 155, 156, 157, 159, 160, 161, 163, 165, 168, 169, 170, 172, 173, 176, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 3318 (start 17) gridRef14x287 := runRef14x287

theorem grid : Lift.gate 179 23 17 frame split 35010
    (Carrier.stop 179 schedule gridRef14x287) = true := by decide +kernel

theorem entered : Lift.Entry rule 35010 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-16,36,33⟩ 178 17 35010
    (Carrier.stop 179 schedule gridRef14x287) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 35010 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 35010 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [12, 26, 40, 54, 68, 81, 82, 83, 87, 88, 91, 92, 93, 95, 96, 97, 98, 99, 104, 109, 112, 115, 116, 117, 125, 128, 129, 130, 131, 134, 135, 136, 140, 144, 145, 146, 147, 148, 152, 153, 154, 155, 156, 157, 159, 160, 161, 163, 165, 168, 169, 170, 172, 173, 176, 177]

theorem transferred : RawEntry witness split 35010 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 35010 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 35010 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=35010) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (35010+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=35010) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 35010 frame ∧
      Highway (fun i => orbit v (35010+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x287
