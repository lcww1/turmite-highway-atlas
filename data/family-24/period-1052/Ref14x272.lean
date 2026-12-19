import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x272 151 0xd00e00f00000000100000000000100200000100000000000100000000100000100200000100000000100000000000000000000100000000100000100200300000000000000100000000000000100200300400500600700800000100000100000100200300400500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 15 "" 16384 2160
#last_grid gridRef14x272 runRef14x272

namespace Ref14x272
def rule := Lift.literal 150 [12, 26, 40, 54, 68, 81, 87, 89, 91, 100, 101, 102, 103, 105, 106, 107, 108, 112, 114, 115, 117, 118, 119, 120, 121, 122, 124, 125, 127, 130, 132, 133, 135, 136, 137, 139, 142, 143, 144, 146, 147]
def split : Second.Split 12 := ⟨8,1,0,1,9,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-16),.south⟩
def schedule := 0xd00e00f00000000100000000000100200000100000000000100000000100000100200000100000000100000000000000000000100000000100000100200300000000000000100000000000000100200300400500600700800000100000100000100200300400500000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 151 schedule :=
  Lift.checked (k:=150) (rs:=[12, 26, 40, 54, 68, 81, 87, 89, 91, 100, 101, 102, 103, 105, 106, 107, 108, 112, 114, 115, 117, 118, 119, 120, 121, 122, 124, 125, 127, 130, 132, 133, 135, 136, 137, 139, 142, 143, 144, 146, 147]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=150) (rs:=[12, 26, 40, 54, 68, 81, 87, 89, 91, 100, 101, 102, 103, 105, 106, 107, 108, 112, 114, 115, 117, 118, 119, 120, 121, 122, 124, 125, 127, 130, 132, 133, 135, 136, 137, 139, 142, 143, 144, 146, 147]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 151 schedule 2160 (start 15) gridRef14x272 := runRef14x272

theorem grid : Lift.gate 151 13 15 frame split 25797
    (Carrier.stop 151 schedule gridRef14x272) = true := by decide +kernel

theorem entered : Lift.Entry rule 25797 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-17,25,32⟩ 150 15 25797
    (Carrier.stop 151 schedule gridRef14x272) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25797 ≤ 150 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25797 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 147 [12, 26, 40, 54, 68, 81, 87, 89, 91, 100, 101, 102, 103, 105, 106, 107, 108, 112, 114, 115, 117, 118, 119, 120, 121, 122, 124, 125, 127, 130, 132, 133, 135, 136, 137, 139, 142, 143, 144, 146, 147]

theorem transferred : RawEntry witness split 25797 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25797 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25797 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25797) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25797+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25797) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 150 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25797 frame ∧
      Highway (fun i => orbit v (25797+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=150) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x272
