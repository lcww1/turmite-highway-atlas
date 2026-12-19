import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runCarry14x365 214 0xd00000100000100200000000100200300000000100200300400500000100000000000000100000100200000100000000000100000000000100200300000000100000000100000100000100200000100000100000100000100000100000100200300400000100000000000000100200300400000000100200000000000000100200300000100000100200300400000100200300400500600700000000100000100200300400500000000000000000100000100200000100200300400500600700000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 23 "" 16384 9538
#last_grid gridCarry14x365 runCarry14x365

namespace Carry14x365
def rule := Lift.literal 213 [12, 26, 40, 54, 68, 81, 82, 83, 84, 85, 93, 96, 98, 99, 100, 101, 102, 108, 110, 111, 119, 124, 126, 130, 131, 132, 133, 136, 137, 142, 143, 144, 145, 147, 152, 154, 156, 158, 160, 162, 165, 167, 169, 170, 172, 173, 177, 178, 179, 181, 182, 183, 185, 188, 190, 191, 192, 193, 195, 201, 202, 206, 207, 210, 212]
def split : Second.Split 12 := ⟨2,10,11,7,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(15,-21),.east⟩
def schedule := 0xd00000100000100200000000100200300000000100200300400500000100000000000000100000100200000100000000000100000000000100200300000000100000000100000100000100200000100000100000100000100000100000100200300400000100000000000000100200300400000000100200000000000000100200300000100000100200300400000100200300400500600700000000100000100200300400500000000000000000100000100200000100200300400500600700000000000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 214 schedule :=
  Lift.checked (k:=213) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 85, 93, 96, 98, 99, 100, 101, 102, 108, 110, 111, 119, 124, 126, 130, 131, 132, 133, 136, 137, 142, 143, 144, 145, 147, 152, 154, 156, 158, 160, 162, 165, 167, 169, 170, 172, 173, 177, 178, 179, 181, 182, 183, 185, 188, 190, 191, 192, 193, 195, 201, 202, 206, 207, 210, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=213) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 84, 85, 93, 96, 98, 99, 100, 101, 102, 108, 110, 111, 119, 124, 126, 130, 131, 132, 133, 136, 137, 142, 143, 144, 145, 147, 152, 154, 156, 158, 160, 162, 165, 167, 169, 170, 172, 173, 177, 178, 179, 181, 182, 183, 185, 188, 190, 191, 192, 193, 195, 201, 202, 206, 207, 210, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 214 schedule 9538 (start 23) gridCarry14x365 := runCarry14x365

theorem grid : Lift.gate 214 22 23 frame split 84318
    (Carrier.stop 214 schedule gridCarry14x365) = true := by decide +kernel

theorem entered : Lift.Entry rule 84318 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-19,-31,49,49⟩ 213 23 84318
    (Carrier.stop 214 schedule gridCarry14x365) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 84318 ≤ 213 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 84318 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [12, 26, 40, 54, 68, 81, 82, 83, 84, 85, 93, 96, 98, 99, 100, 101, 102, 108, 110, 111, 119, 124, 126, 130, 131, 132, 133, 136, 137, 142, 143, 144, 145, 147, 152, 154, 156, 158, 160, 162, 165, 167, 169, 170, 172, 173, 177, 178, 179, 181, 182, 183, 185, 188, 190, 191, 192, 193, 195, 201, 202, 206, 207, 210, 212]

theorem transferred : RawEntry witness split 84318 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 84318 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 84318 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=84318) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (84318+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=84318) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 213 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 84318 frame ∧
      Highway (fun i => orbit v (84318+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=213) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Carry14x365
