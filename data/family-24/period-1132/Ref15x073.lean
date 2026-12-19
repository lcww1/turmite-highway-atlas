import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x073 183 0xe00000100200000100200300400500000100000000000000100000100000100200000100000000100200300400500000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 4407
#last_grid gridRef15x073 runRef15x073

namespace Ref15x073
def rule := Lift.literal 182 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 157, 158, 160, 163, 165, 167, 168, 169, 170, 172, 178, 181]
def split : Second.Split 13 := ⟨10,6,10,0,5,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xe00000100200000100200300400500000100000000000000100000100000100200000100000000100200300400500000100000000000000100200000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 183 schedule :=
  Lift.checked (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 157, 158, 160, 163, 165, 167, 168, 169, 170, 172, 178, 181]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=182) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 157, 158, 160, 163, 165, 167, 168, 169, 170, 172, 178, 181]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 183 schedule 4407 (start 19) gridRef15x073 := runRef15x073

theorem grid : Lift.gate 183 13 19 frame split 38915
    (Carrier.stop 183 schedule gridRef15x073) = true := by decide +kernel

theorem entered : Lift.Entry rule 38915 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-12,32,31⟩ 182 19 38915
    (Carrier.stop 183 schedule gridRef15x073) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38915 ≤ 182 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38915 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 181 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 146, 147, 148, 149, 151, 157, 158, 160, 163, 165, 167, 168, 169, 170, 172, 178, 181]

theorem transferred : RawEntry witness split 38915 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38915 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38915 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=38915) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38915+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=38915) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 182 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38915 frame ∧
      Highway (fun i => orbit v (38915+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=182) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x073
