import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x349 239 0xe00000000000100000100200300400500000100000000000100200300400000000100200300000000100000100000000100000000100000000100000000100200000000100000100000100000100000000100000100200300400500600700000100000000100200300000100200300400000000100000100000100000000100000000100200000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 19 "" 16384 8292
#last_grid gridRef15x349 runRef15x349

namespace Ref15x349
def rule := Lift.literal 238 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 152, 153, 155, 156, 158, 160, 162, 163, 168, 172, 173, 175, 183, 185, 186, 188, 190, 192, 194, 195, 198, 199, 201, 202, 204, 205, 207, 208, 210, 212, 213, 217, 218, 223, 224, 225, 227, 233, 235, 236, 237]
def split : Second.Split 13 := ⟨8,11,0,2,0,13,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-1,-18),.south⟩
def schedule := 0xe00000000000100000100200300400500000100000000000100200300400000000100200300000000100000100000000100000000100000000100000000100200000000100000100000100000100000000100000100200300400500600700000100000000100200300000100200300400000000100000100000100000000100000000100200000000000000100200300400000100000000100000000100000100200300000100000000000000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 239 schedule :=
  Lift.checked (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 152, 153, 155, 156, 158, 160, 162, 163, 168, 172, 173, 175, 183, 185, 186, 188, 190, 192, 194, 195, 198, 199, 201, 202, 204, 205, 207, 208, 210, 212, 213, 217, 218, 223, 224, 225, 227, 233, 235, 236, 237]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=238) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 152, 153, 155, 156, 158, 160, 162, 163, 168, 172, 173, 175, 183, 185, 186, 188, 190, 192, 194, 195, 198, 199, 201, 202, 204, 205, 207, 208, 210, 212, 213, 217, 218, 223, 224, 225, 227, 233, 235, 236, 237]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 239 schedule 8292 (start 19) gridRef15x349 := runRef15x349

theorem grid : Lift.gate 239 17 19 frame split 67521
    (Carrier.stop 239 schedule gridRef15x349) = true := by decide +kernel

theorem entered : Lift.Entry rule 67521 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-23,41,37⟩ 238 19 67521
    (Carrier.stop 239 schedule gridRef15x349) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 67521 ≤ 238 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 67521 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 237 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 125, 126, 127, 129, 133, 135, 136, 138, 139, 141, 146, 147, 148, 149, 152, 153, 155, 156, 158, 160, 162, 163, 168, 172, 173, 175, 183, 185, 186, 188, 190, 192, 194, 195, 198, 199, 201, 202, 204, 205, 207, 208, 210, 212, 213, 217, 218, 223, 224, 225, 227, 233, 235, 236, 237]

theorem transferred : RawEntry witness split 67521 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 67521 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 67521 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=67521) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (67521+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=67521) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 238 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 67521 frame ∧
      Highway (fun i => orbit v (67521+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=238) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x349
