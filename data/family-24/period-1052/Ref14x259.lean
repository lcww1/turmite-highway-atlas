import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x259 133 0xd00000000000100000100000100000100000100000100200300400000000100000000000000000100000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 2409
#last_grid gridRef14x259 runRef14x259

namespace Ref14x259
def rule := Lift.literal 132 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 119, 121, 123, 125, 127, 129, 130, 131]
def split : Second.Split 12 := ⟨8,2,0,1,8,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-6,-11),.south⟩
def schedule := 0xd00000000000100000100000100000100000100000100200300400000000100000000000000000100000000000000100200300400500000000100000000000100000000100000100200300000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 133 schedule :=
  Lift.checked (k:=132) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 119, 121, 123, 125, 127, 129, 130, 131]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=132) (rs:=[12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 119, 121, 123, 125, 127, 129, 130, 131]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 133 schedule 2409 (start 20) gridRef14x259 := runRef14x259

theorem grid : Lift.gate 133 13 20 frame split 25191
    (Carrier.stop 133 schedule gridRef14x259) = true := by decide +kernel

theorem entered : Lift.Entry rule 25191 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-12,29,27⟩ 132 20 25191
    (Carrier.stop 133 schedule gridRef14x259) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 25191 ≤ 132 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 25191 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 131 [12, 26, 40, 54, 68, 81, 82, 86, 88, 89, 91, 92, 93, 95, 96, 102, 103, 104, 105, 107, 108, 109, 110, 111, 113, 114, 119, 121, 123, 125, 127, 129, 130, 131]

theorem transferred : RawEntry witness split 25191 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 25191 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 25191 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25191) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (25191+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=25191) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 132 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 25191 frame ∧
      Highway (fun i => orbit v (25191+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=132) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x259
