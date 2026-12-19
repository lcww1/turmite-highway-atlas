import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x689 220 0xe00000100200300400000100200000100000000000100200300400500600000000000100200300400000000100000100000000000000100200000000000100200300400500600700000100200000000100200300000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 7703
#last_grid gridRef15x689 runRef15x689

namespace Ref15x689
def rule := Lift.literal 219 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 167, 168, 171, 179, 180, 181, 184, 185, 186, 187, 189, 191, 192, 197, 198, 199, 206, 207, 208, 210, 213, 218]
def split : Second.Split 13 := ⟨6,10,10,4,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100200300400000100200000100000000000100200300400500600000000000100200300400000000100000100000000000000100200000000000100200300400500600700000100200000000100200300000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 220 schedule :=
  Lift.checked (k:=219) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 167, 168, 171, 179, 180, 181, 184, 185, 186, 187, 189, 191, 192, 197, 198, 199, 206, 207, 208, 210, 213, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=219) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 167, 168, 171, 179, 180, 181, 184, 185, 186, 187, 189, 191, 192, 197, 198, 199, 206, 207, 208, 210, 213, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 220 schedule 7703 (start 24) gridRef15x689 := runRef15x689

theorem grid : Lift.gate 220 13 24 frame split 60699
    (Carrier.stop 220 schedule gridRef15x689) = true := by decide +kernel

theorem entered : Lift.Entry rule 60699 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-14,40,39⟩ 219 24 60699
    (Carrier.stop 220 schedule gridRef15x689) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60699 ≤ 219 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60699 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 167, 168, 171, 179, 180, 181, 184, 185, 186, 187, 189, 191, 192, 197, 198, 199, 206, 207, 208, 210, 213, 218]

theorem transferred : RawEntry witness split 60699 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60699 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60699 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=60699) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60699+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=60699) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 219 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60699 frame ∧
      Highway (fun i => orbit v (60699+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=219) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x689
