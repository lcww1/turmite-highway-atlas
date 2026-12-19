import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x080 191 0xe00000100000100200000100200000100200300000100000000100200000100200000000000100000000100000000100000000100200000100000100200300000100000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 5941
#last_grid gridRef15x080 runRef15x080

namespace Ref15x080
def rule := Lift.literal 190 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 148, 152, 154, 157, 158, 160, 161, 163, 164, 166, 167, 168, 171, 174, 175, 177, 181, 184, 187, 189]
def split : Second.Split 13 := ⟨10,6,3,0,5,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00000100000100200000100200000100200300000100000000100200000100200000000000100000000100000000100000000100200000100000100200300000100000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 191 schedule :=
  Lift.checked (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 148, 152, 154, 157, 158, 160, 161, 163, 164, 166, 167, 168, 171, 174, 175, 177, 181, 184, 187, 189]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=190) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 148, 152, 154, 157, 158, 160, 161, 163, 164, 166, 167, 168, 171, 174, 175, 177, 181, 184, 187, 189]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 191 schedule 5941 (start 19) gridRef15x080 := runRef15x080

theorem grid : Lift.gate 191 13 19 frame split 44887
    (Carrier.stop 191 schedule gridRef15x080) = true := by decide +kernel

theorem entered : Lift.Entry rule 44887 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-12,33,30⟩ 190 19 44887
    (Carrier.stop 191 schedule gridRef15x080) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44887 ≤ 190 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44887 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 189 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 148, 152, 154, 157, 158, 160, 161, 163, 164, 166, 167, 168, 171, 174, 175, 177, 181, 184, 187, 189]

theorem transferred : RawEntry witness split 44887 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44887 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44887 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44887) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44887+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=44887) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 190 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44887 frame ∧
      Highway (fun i => orbit v (44887+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=190) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x080
