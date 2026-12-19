import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x202 195 0xe00f01001101201300000100000000000000100000100000100200000100000100000100200300400000000100000000100200300400000100000100200300000000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 50 "" 16384 11730
#last_grid gridRef15x202 runRef15x202

namespace Ref15x202
def rule := Lift.literal 194 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 156, 158, 163, 164, 166, 167, 172, 174, 176, 179, 181, 183, 184, 185, 186, 188]
def split : Second.Split 13 := ⟨9,9,7,1,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-12),.south⟩
def schedule := 0xe00f01001101201300000100000000000000100000100000100200000100000100000100200300400000000100000000100200300400000100000100200300000000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 156, 158, 163, 164, 166, 167, 172, 174, 176, 179, 181, 183, 184, 185, 186, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=194) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 156, 158, 163, 164, 166, 167, 172, 174, 176, 179, 181, 183, 184, 185, 186, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 11730 (start 50) gridRef15x202 := runRef15x202

theorem grid : Lift.gate 195 16 50 frame split 104505
    (Carrier.stop 195 schedule gridRef15x202) = true := by decide +kernel

theorem entered : Lift.Entry rule 104505 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-46,-16,68,41⟩ 194 50 104505
    (Carrier.stop 195 schedule gridRef15x202) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 104505 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 104505 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 152, 156, 158, 163, 164, 166, 167, 172, 174, 176, 179, 181, 183, 184, 185, 186, 188]

theorem transferred : RawEntry witness split 104505 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 104505 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 104505 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=104505) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (104505+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=104505) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 104505 frame ∧
      Highway (fun i => orbit v (104505+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x202
