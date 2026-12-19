import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x322 191 0xe00000100200000100000100200300000100200000100200000100000100000100000000000000100000000000000000000000000100200300400500600000100000000000000000000000000000100200300400500600000000100000000100200300400500600000000000000000100000100200000000100200300400000000000100200300000000100200300000100000000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 12573
#last_grid gridRef15x322 runRef15x322

namespace Ref15x322
def rule := Lift.literal 190 [13, 28, 43, 58, 73, 87, 88, 91, 92, 93, 95, 99, 100, 104, 105, 106, 111, 112, 115, 117, 118, 119, 120, 121, 128, 129, 131, 132, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149, 156, 157, 158, 159, 160, 161, 162, 163, 165, 166, 167, 168, 170, 172, 174, 177, 180, 184, 186, 189]
def split : Second.Split 13 := ⟨9,0,13,1,11,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-19),.south⟩
def schedule := 0xe00000100200000100000100200300000100200000100200000100000100000100000000000000100000000000000000000000000100200300400500600000100000000000000000000000000000100200300400500600000000100000000100200300400500600000000000000000100000100200000000100200300400000000000100200300000000100200300000100000000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 93, 95, 99, 100, 104, 105, 106, 111, 112, 115, 117, 118, 119, 120, 121, 128, 129, 131, 132, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149, 156, 157, 158, 159, 160, 161, 162, 163, 165, 166, 167, 168, 170, 172, 174, 177, 180, 184, 186, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 93, 95, 99, 100, 104, 105, 106, 111, 112, 115, 117, 118, 119, 120, 121, 128, 129, 131, 132, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149, 156, 157, 158, 159, 160, 161, 162, 163, 165, 166, 167, 168, 170, 172, 174, 177, 180, 184, 186, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 12573 (start 22) gridRef15x322 := runRef15x322

theorem grid : Lift.gate 191 23 22 frame split 104675
    (Carrier.stop 191 schedule gridRef15x322) = true := by decide +kernel

theorem entered : Lift.Entry rule 104675 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-30,51,48⟩ 190 22 104675
    (Carrier.stop 191 schedule gridRef15x322) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104675 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104675 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [13, 28, 43, 58, 73, 87, 88, 91, 92, 93, 95, 99, 100, 104, 105, 106, 111, 112, 115, 117, 118, 119, 120, 121, 128, 129, 131, 132, 139, 140, 141, 142, 143, 144, 145, 146, 147, 149, 156, 157, 158, 159, 160, 161, 162, 163, 165, 166, 167, 168, 170, 172, 174, 177, 180, 184, 186, 189]

theorem transferred : RawEntry witness split 104675 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104675 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104675 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=104675) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104675+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=104675) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 104675 frame ∧
      Highway (fun i => orbit v (104675+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x322
