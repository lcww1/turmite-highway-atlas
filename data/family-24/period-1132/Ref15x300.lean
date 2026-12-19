import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x300 204 0xe00f01000000000000100200000100000100000000100000100200000000100200300000000100000100200000000000000100200300400000000000000100200300000000100000100200300000000000100200300000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 33 "" 16384 8540
#last_grid gridRef15x300 runRef15x300

namespace Ref15x300
def rule := Lift.literal 203 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 159, 163, 164, 165, 166, 171, 172, 173, 174, 177, 179, 180, 184, 185, 188, 190, 191, 193, 195, 198, 199, 200]
def split : Second.Split 13 := ⟨1,9,6,9,2,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-9,-14),.south⟩
def schedule := 0xe00f01000000000000100200000100000100000000100000100200000000100200300000000100000100200000000000000100200300400000000000000100200300000000100000100200300000000000100200300000000000100000000100200300400500600700000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 159, 163, 164, 165, 166, 171, 172, 173, 174, 177, 179, 180, 184, 185, 188, 190, 191, 193, 195, 198, 199, 200]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=203) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 159, 163, 164, 165, 166, 171, 172, 173, 174, 177, 179, 180, 184, 185, 188, 190, 191, 193, 195, 198, 199, 200]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 8540 (start 33) gridRef15x300 := runRef15x300

theorem grid : Lift.gate 204 13 33 frame split 72833
    (Carrier.stop 204 schedule gridRef15x300) = true := by decide +kernel

theorem entered : Lift.Entry rule 72833 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-15,46,37⟩ 203 33 72833
    (Carrier.stop 204 schedule gridRef15x300) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72833 ≤ 203 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72833 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 200 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 141, 142, 144, 145, 146, 150, 151, 152, 156, 158, 159, 163, 164, 165, 166, 171, 172, 173, 174, 177, 179, 180, 184, 185, 188, 190, 191, 193, 195, 198, 199, 200]

theorem transferred : RawEntry witness split 72833 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72833 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72833 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=72833) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72833+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=72833) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 203 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72833 frame ∧
      Highway (fun i => orbit v (72833+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=203) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x300
