import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x244 193 0xe00000100200300000100200300400500600000100000000100000000100000100000100200300400000100000100200000100000000000000000000000100000100200300400000100000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 33 "" 16384 7122
#last_grid gridRef15x244 runRef15x244

namespace Ref15x244
def rule := Lift.literal 192 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 145, 150, 152, 153, 154, 155, 156, 157, 158, 160, 163, 165, 170, 172, 174, 175, 177, 178, 180, 187, 191]
def split : Second.Split 13 := ⟨9,6,7,1,5,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00000100200300000100200300400500600000100000000100000000100000100000100200300400000100000100200000100000000000000000000000100000100200300400000100000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 193 schedule :=
  Lift.checked (k:=192) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 145, 150, 152, 153, 154, 155, 156, 157, 158, 160, 163, 165, 170, 172, 174, 175, 177, 178, 180, 187, 191]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=192) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 145, 150, 152, 153, 154, 155, 156, 157, 158, 160, 163, 165, 170, 172, 174, 175, 177, 178, 180, 187, 191]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 193 schedule 7122 (start 33) gridRef15x244 := runRef15x244

theorem grid : Lift.gate 193 14 33 frame split 58033
    (Carrier.stop 193 schedule gridRef15x244) = true := by decide +kernel

theorem entered : Lift.Entry rule 58033 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-14,46,37⟩ 192 33 58033
    (Carrier.stop 193 schedule gridRef15x244) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 58033 ≤ 192 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 58033 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 191 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 145, 150, 152, 153, 154, 155, 156, 157, 158, 160, 163, 165, 170, 172, 174, 175, 177, 178, 180, 187, 191]

theorem transferred : RawEntry witness split 58033 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 58033 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 58033 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=58033) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (58033+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=58033) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 192 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 58033 frame ∧
      Highway (fun i => orbit v (58033+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=192) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x244
