import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x069 214 0xe00000100200000000100200000100200000100000100000000000000100200300400000000000100000100200300400500600700800900000100200000100200000000100200000100000100000100200300000000000000100000100000000100200000000000100000100200300000100200300000000000000100200300400500000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 27 "" 16384 9663
#last_grid gridRef15x069 runRef15x069

namespace Ref15x069
def rule := Lift.literal 213 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 132, 133, 134, 135, 139, 143, 145, 146, 147, 150, 151, 153, 155, 156, 157, 158, 162, 164, 166, 169, 170, 173, 176, 186, 188, 189, 190, 195, 196, 197, 198, 200, 202, 205, 208, 209, 212]
def split : Second.Split 13 := ⟨0,4,13,10,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xe00000100200000000100200000100200000100000100000000000000100200300400000000000100000100200300400500600700800900000100200000100200000000100200000100000100000100200300000000000000100000100000000100200000000000100000100200300000100200300000000000000100200300400500000100000100000100000000100000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 132, 133, 134, 135, 139, 143, 145, 146, 147, 150, 151, 153, 155, 156, 157, 158, 162, 164, 166, 169, 170, 173, 176, 186, 188, 189, 190, 195, 196, 197, 198, 200, 202, 205, 208, 209, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=213) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 132, 133, 134, 135, 139, 143, 145, 146, 147, 150, 151, 153, 155, 156, 157, 158, 162, 164, 166, 169, 170, 173, 176, 186, 188, 189, 190, 195, 196, 197, 198, 200, 202, 205, 208, 209, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 9663 (start 27) gridRef15x069 := runRef15x069

theorem grid : Lift.gate 214 13 27 frame split 81431
    (Carrier.stop 214 schedule gridRef15x069) = true := by decide +kernel

theorem entered : Lift.Entry rule 81431 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-20,49,39⟩ 213 27 81431
    (Carrier.stop 214 schedule gridRef15x069) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 81431 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 81431 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 119, 120, 122, 124, 126, 132, 133, 134, 135, 139, 143, 145, 146, 147, 150, 151, 153, 155, 156, 157, 158, 162, 164, 166, 169, 170, 173, 176, 186, 188, 189, 190, 195, 196, 197, 198, 200, 202, 205, 208, 209, 212]

theorem transferred : RawEntry witness split 81431 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 81431 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 81431 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=81431) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (81431+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=81431) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 81431 frame ∧
      Highway (fun i => orbit v (81431+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x069
