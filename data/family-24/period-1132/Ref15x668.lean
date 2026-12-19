import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x668 246 0xe00000100200000000000100200000000100000000000000100000100200000000100200000000000100200000100000100200300400000000100000000100200300400000100200300000000000100000000100200000100000100200300000100200300000000100200300400500000100000100200300000000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 20 "" 16384 9630
#last_grid gridRef15x668 runRef15x668

namespace Ref15x668
def rule := Lift.literal 245 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 171, 177, 178, 182, 186, 188, 191, 192, 194, 195, 196, 200, 205, 206, 208, 209, 214, 216, 219, 220, 221, 224, 225, 228, 230, 231, 232, 233, 235, 236, 239, 240, 241, 244]
def split : Second.Split 13 := ⟨7,0,3,3,11,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xe00000100200000000000100200000000100000000000000100000100200000000100200000000000100200000100000100200300400000000100000000100200300400000100200300000000000100000000100200000100000100200300000100200300000000100200300400500000100000100200300000000000100000100200000000000100000100000100200300400500600000100200000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 246 schedule :=
  Lift.checked (k:=245) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 171, 177, 178, 182, 186, 188, 191, 192, 194, 195, 196, 200, 205, 206, 208, 209, 214, 216, 219, 220, 221, 224, 225, 228, 230, 231, 232, 233, 235, 236, 239, 240, 241, 244]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=245) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 171, 177, 178, 182, 186, 188, 191, 192, 194, 195, 196, 200, 205, 206, 208, 209, 214, 216, 219, 220, 221, 224, 225, 228, 230, 231, 232, 233, 235, 236, 239, 240, 241, 244]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 246 schedule 9630 (start 20) gridRef15x668 := runRef15x668

theorem grid : Lift.gate 246 13 20 frame split 61577
    (Carrier.stop 246 schedule gridRef15x668) = true := by decide +kernel

theorem entered : Lift.Entry rule 61577 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-15,33,34⟩ 245 20 61577
    (Carrier.stop 246 schedule gridRef15x668) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 61577 ≤ 245 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 61577 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 244 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 145, 152, 154, 156, 157, 158, 161, 163, 164, 165, 169, 171, 177, 178, 182, 186, 188, 191, 192, 194, 195, 196, 200, 205, 206, 208, 209, 214, 216, 219, 220, 221, 224, 225, 228, 230, 231, 232, 233, 235, 236, 239, 240, 241, 244]

theorem transferred : RawEntry witness split 61577 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 61577 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 61577 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61577) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (61577+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=61577) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 245 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 61577 frame ∧
      Highway (fun i => orbit v (61577+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=245) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x668
