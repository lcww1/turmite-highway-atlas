import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x310 201 0xe00000000100000100200300400500000100000000000000000100200000000100200000100200300400500600700800000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 6805
#last_grid gridRef15x310 runRef15x310

namespace Ref15x310
def rule := Lift.literal 200 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 177, 180, 181, 184, 185, 186, 187, 188, 190, 196, 198, 199]
def split : Second.Split 13 := ⟨1,10,2,9,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00000000100000100200300400500000100000000000000000100200000000100200000100200300400500600700800000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 201 schedule :=
  Lift.checked (k:=200) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 177, 180, 181, 184, 185, 186, 187, 188, 190, 196, 198, 199]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=200) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 177, 180, 181, 184, 185, 186, 187, 188, 190, 196, 198, 199]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 201 schedule 6805 (start 17) gridRef15x310 := runRef15x310

theorem grid : Lift.gate 201 18 17 frame split 57995
    (Carrier.stop 201 schedule gridRef15x310) = true := by decide +kernel

theorem entered : Lift.Entry rule 57995 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-17,33,41⟩ 200 17 57995
    (Carrier.stop 201 schedule gridRef15x310) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57995 ≤ 200 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57995 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 199 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 177, 180, 181, 184, 185, 186, 187, 188, 190, 196, 198, 199]

theorem transferred : RawEntry witness split 57995 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57995 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57995 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57995) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57995+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57995) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 200 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57995 frame ∧
      Highway (fun i => orbit v (57995+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=200) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x310
