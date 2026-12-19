import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x314 197 0xe00000100200300400000000100000000000100200000100200000000100000000100000100000000100200300000000000000100200300000000100000100200300000000000100200300000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 5891
#last_grid gridRef15x314 runRef15x314

namespace Ref15x314
def rule := Lift.literal 196 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 159, 163, 164, 165, 166, 170, 171, 173, 175, 176, 178, 179, 182, 185, 186, 187, 189, 190, 195]
def split : Second.Split 13 := ⟨9,1,7,1,10,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,-13),.south⟩
def schedule := 0xe00000100200300400000000100000000000100200000100200000000100000000100000100000000100200300000000000000100200300000000100000100200300000000000100200300000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 159, 163, 164, 165, 166, 170, 171, 173, 175, 176, 178, 179, 182, 185, 186, 187, 189, 190, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 159, 163, 164, 165, 166, 170, 171, 173, 175, 176, 178, 179, 182, 185, 186, 187, 189, 190, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 5891 (start 21) gridRef15x314 := runRef15x314

theorem grid : Lift.gate 197 13 21 frame split 47031
    (Carrier.stop 197 schedule gridRef15x314) = true := by decide +kernel

theorem entered : Lift.Entry rule 47031 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-14,34,31⟩ 196 21 47031
    (Carrier.stop 197 schedule gridRef15x314) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47031 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47031 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 159, 163, 164, 165, 166, 170, 171, 173, 175, 176, 178, 179, 182, 185, 186, 187, 189, 190, 195]

theorem transferred : RawEntry witness split 47031 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47031 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47031 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=47031) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47031+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=47031) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47031 frame ∧
      Highway (fun i => orbit v (47031+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x314
