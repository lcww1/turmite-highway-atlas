import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x697 216 0xe00f01000000100200300400000100000000000000000100200000000000000000000100000000100000000100000100000000100200000000000000000000000000000100200300400000100000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 25 "" 16384 11371
#last_grid gridRef15x697 runRef15x697

namespace Ref15x697
def rule := Lift.literal 215 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 185, 187, 188, 190, 191, 193, 194, 195, 196, 197, 198, 201, 202, 203, 204, 205, 207, 212]
def split : Second.Split 13 := ⟨6,10,2,4,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00f01000000100200300400000100000000000000000100200000000000000000000100000000100000000100000100000000100200000000000000000000000000000100200300400000100000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 216 schedule :=
  Lift.checked (k:=215) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 185, 187, 188, 190, 191, 193, 194, 195, 196, 197, 198, 201, 202, 203, 204, 205, 207, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=215) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 185, 187, 188, 190, 191, 193, 194, 195, 196, 197, 198, 201, 202, 203, 204, 205, 207, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 216 schedule 11371 (start 25) gridRef15x697 := runRef15x697

theorem grid : Lift.gate 216 24 25 frame split 95995
    (Carrier.stop 216 schedule gridRef15x697) = true := by decide +kernel

theorem entered : Lift.Entry rule 95995 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-23,44,52⟩ 215 25 95995
    (Carrier.stop 216 schedule gridRef15x697) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 95995 ≤ 215 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 95995 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 185, 187, 188, 190, 191, 193, 194, 195, 196, 197, 198, 201, 202, 203, 204, 205, 207, 212]

theorem transferred : RawEntry witness split 95995 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 95995 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 95995 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=95995) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (95995+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=95995) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 215 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 95995 frame ∧
      Highway (fun i => orbit v (95995+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=215) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x697
