import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x657 222 0x1001101200000100000000100000100200000000000100200300000100200300000100200300400000100000100000000100000000100000100200300400500000100200300000000000000100000000100000000100200300400000000000000000000100200000000000000000100200300000000100200300400500000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 23 "" 16384 3947
#last_grid gridRef17x657 runRef17x657

namespace Ref17x657
def rule := Lift.literal 221 [15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 185, 187, 188, 190, 191, 193, 195, 200, 204, 208, 209, 210, 213, 215, 216, 218]
def split : Second.Split 15 := ⟨2,13,1,10,0,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-16,-17),.south⟩
def schedule := 0x1001101200000100000000100000100200000000000100200300000100200300000100200300400000100000100000000100000000100000100200300400500000100200300000000000000100000000100000000100200300400000000000000000000100200000000000000000100200300000000100200300400500000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 222 schedule :=
  Lift.checked (k:=221) (rs:=[15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 185, 187, 188, 190, 191, 193, 195, 200, 204, 208, 209, 210, 213, 215, 216, 218]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=221) (rs:=[15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 185, 187, 188, 190, 191, 193, 195, 200, 204, 208, 209, 210, 213, 215, 216, 218]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 222 schedule 3947 (start 23) gridRef17x657 := runRef17x657

theorem grid : Lift.gate 222 13 23 frame split 51179
    (Carrier.stop 222 schedule gridRef17x657) = true := by decide +kernel

theorem entered : Lift.Entry rule 51179 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-18,28,39⟩ 221 23 51179
    (Carrier.stop 222 schedule gridRef17x657) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51179 ≤ 221 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51179 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 218 [15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 157, 158, 159, 160, 161, 166, 167, 169, 170, 172, 173, 174, 175, 179, 185, 187, 188, 190, 191, 193, 195, 200, 204, 208, 209, 210, 213, 215, 216, 218]

theorem transferred : RawEntry witness split 51179 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51179 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51179 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=51179) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51179+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=51179) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 221 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51179 frame ∧
      Highway (fun i => orbit v (51179+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=221) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x657
