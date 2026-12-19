import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x880 175 0xe00000000100000100000000000000100000000000000000100000000000100000100200300000100200000100000100200300000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2008
#last_grid gridRef15x880 runRef15x880

namespace Ref15x880
def rule := Lift.literal 174 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 144, 146, 149, 153, 155, 156, 157, 159, 160, 161, 162, 163, 165, 166, 167, 168, 170, 172, 173]
def split : Second.Split 13 := ⟨5,9,1,5,2,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00000000100000100000000000000100000000000000000100000000000100000100200300000100200000100000100200300000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 144, 146, 149, 153, 155, 156, 157, 159, 160, 161, 162, 163, 165, 166, 167, 168, 170, 172, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=174) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 144, 146, 149, 153, 155, 156, 157, 159, 160, 161, 162, 163, 165, 166, 167, 168, 170, 172, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 2008 (start 11) gridRef15x880 := runRef15x880

theorem grid : Lift.gate 175 20 11 frame split 27558
    (Carrier.stop 175 schedule gridRef15x880) = true := by decide +kernel

theorem entered : Lift.Entry rule 27558 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,34,33⟩ 174 11 27558
    (Carrier.stop 175 schedule gridRef15x880) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 27558 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 27558 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 173 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 144, 146, 149, 153, 155, 156, 157, 159, 160, 161, 162, 163, 165, 166, 167, 168, 170, 172, 173]

theorem transferred : RawEntry witness split 27558 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 27558 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 27558 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=27558) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (27558+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=27558) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 27558 frame ∧
      Highway (fun i => orbit v (27558+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x880
