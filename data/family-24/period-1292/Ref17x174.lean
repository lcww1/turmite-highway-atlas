import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x174 204 0x1000000100000100200000000100200300400000100000000100200300400500000100200000000100000100000100000100000000100000000100000100000100200300400500000100200000000000000000100200300000000100200300400500000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 21 "" 16384 3301
#last_grid gridRef17x174 runRef17x174

namespace Ref17x174
def rule := Lift.literal 203 [15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 162, 164, 166, 167, 169, 170, 172, 174, 176, 178, 179, 182, 188, 189, 191, 196, 197, 200, 202]
def split : Second.Split 15 := ⟨12,3,1,0,10,14,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0x1000000100000100200000000100200300400000100000000100200300400500000100200000000100000100000100000100000000100000000100000100000100200300400500000100200000000000000000100200300000000100200300400500000000100200000100200000000100200300400500600000100000100000000000000000100200300000100200300400500600700000000000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 204 schedule :=
  Lift.checked (k:=203) (rs:=[15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 162, 164, 166, 167, 169, 170, 172, 174, 176, 178, 179, 182, 188, 189, 191, 196, 197, 200, 202]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=203) (rs:=[15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 162, 164, 166, 167, 169, 170, 172, 174, 176, 178, 179, 182, 188, 189, 191, 196, 197, 200, 202]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 204 schedule 3301 (start 21) gridRef17x174 := runRef17x174

theorem grid : Lift.gate 204 13 21 frame split 41575
    (Carrier.stop 204 schedule gridRef17x174) = true := by decide +kernel

theorem entered : Lift.Entry rule 41575 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,30,35⟩ 203 21 41575
    (Carrier.stop 204 schedule gridRef17x174) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 41575 ≤ 203 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 41575 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 202 [15, 32, 49, 66, 83, 100, 101, 102, 103, 111, 115, 116, 117, 118, 119, 121, 123, 130, 131, 134, 137, 138, 144, 145, 149, 150, 151, 152, 153, 156, 162, 164, 166, 167, 169, 170, 172, 174, 176, 178, 179, 182, 188, 189, 191, 196, 197, 200, 202]

theorem transferred : RawEntry witness split 41575 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 41575 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 41575 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=41575) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (41575+i)) 1292 (-2,-2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=41575) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 203 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 41575 frame ∧
      Highway (fun i => orbit v (41575+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=203) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x174
