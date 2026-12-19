import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x252 207 0xe00f00000000000000000100000000100000100000100200000000000100200300000100000000000100200000100000000000000000000000100000000000100000000100000100000000000000100200000000000100200300000000000100200000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 7217
#last_grid gridRef15x252 runRef15x252

namespace Ref15x252
def rule := Lift.literal 206 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 144, 145, 146, 150, 151, 152, 155, 156, 157, 158, 160, 162, 163, 165, 166, 167, 169, 170, 171, 172, 173, 174, 175, 177, 180, 181, 182, 184, 188, 189, 190, 193, 195, 197, 198, 200, 201, 202, 203, 204]
def split : Second.Split 13 := ⟨9,5,13,1,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00f00000000000000000100000000100000100000100200000000000100200300000100000000000100200000100000000000000000000000100000000000100000000100000100000000000000100200000000000100200300000000000100200000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 144, 145, 146, 150, 151, 152, 155, 156, 157, 158, 160, 162, 163, 165, 166, 167, 169, 170, 171, 172, 173, 174, 175, 177, 180, 181, 182, 184, 188, 189, 190, 193, 195, 197, 198, 200, 201, 202, 203, 204]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=206) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 144, 145, 146, 150, 151, 152, 155, 156, 157, 158, 160, 162, 163, 165, 166, 167, 169, 170, 171, 172, 173, 174, 175, 177, 180, 181, 182, 184, 188, 189, 190, 193, 195, 197, 198, 200, 201, 202, 203, 204]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 7217 (start 17) gridRef15x252 := runRef15x252

theorem grid : Lift.gate 207 13 17 frame split 64951
    (Carrier.stop 207 schedule gridRef15x252) = true := by decide +kernel

theorem entered : Lift.Entry rule 64951 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,44,37⟩ 206 17 64951
    (Carrier.stop 207 schedule gridRef15x252) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64951 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64951 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 204 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 144, 145, 146, 150, 151, 152, 155, 156, 157, 158, 160, 162, 163, 165, 166, 167, 169, 170, 171, 172, 173, 174, 175, 177, 180, 181, 182, 184, 188, 189, 190, 193, 195, 197, 198, 200, 201, 202, 203, 204]

theorem transferred : RawEntry witness split 64951 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64951 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64951 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=64951) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64951+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=64951) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64951 frame ∧
      Highway (fun i => orbit v (64951+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x252
