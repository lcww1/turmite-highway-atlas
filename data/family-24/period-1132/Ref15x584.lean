import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x584 237 0xe00000000000000000100200000000100000000000000100000000000000100200300000000100000000000100200000100200000100200000000000100000000100200000000100200000100000100000100200000000000100200000100000100200000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 11989
#last_grid gridRef15x584 runRef15x584

namespace Ref15x584
def rule := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 178, 179, 180, 183, 185, 187, 190, 191, 194, 195, 197, 198, 199, 202, 205, 208, 209, 210, 212, 213, 217, 218, 219, 220, 222, 223, 224, 225, 227, 228, 231, 232, 233, 234, 235]
def split : Second.Split 13 := ⟨3,5,10,7,6,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000000000000000100200000000100000000000000100000000000000100200300000000100000000000100200000100200000100200000000000100000000100200000000100200000100000100000100200000000000100200000100000100200000000100200300000000000000100200300000100200300400500000100200300400500000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 178, 179, 180, 183, 185, 187, 190, 191, 194, 195, 197, 198, 199, 202, 205, 208, 209, 210, 212, 213, 217, 218, 219, 220, 222, 223, 224, 225, 227, 228, 231, 232, 233, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 178, 179, 180, 183, 185, 187, 190, 191, 194, 195, 197, 198, 199, 202, 205, 208, 209, 210, 212, 213, 217, 218, 219, 220, 222, 223, 224, 225, 227, 228, 231, 232, 233, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 11989 (start 20) gridRef15x584 := runRef15x584

theorem grid : Lift.gate 237 14 20 frame split 76375
    (Carrier.stop 237 schedule gridRef15x584) = true := by decide +kernel

theorem entered : Lift.Entry rule 76375 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,40,37⟩ 236 20 76375
    (Carrier.stop 237 schedule gridRef15x584) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 76375 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 76375 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 152, 158, 162, 163, 164, 165, 169, 170, 173, 175, 178, 179, 180, 183, 185, 187, 190, 191, 194, 195, 197, 198, 199, 202, 205, 208, 209, 210, 212, 213, 217, 218, 219, 220, 222, 223, 224, 225, 227, 228, 231, 232, 233, 234, 235]

theorem transferred : RawEntry witness split 76375 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 76375 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 76375 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=76375) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (76375+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=76375) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 76375 frame ∧
      Highway (fun i => orbit v (76375+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x584
