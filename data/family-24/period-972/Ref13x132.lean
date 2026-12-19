import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x132 172 0xc00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100000100200300400000000000000000100000000100000000000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 21 "" 16384 5653
#last_grid gridRef13x132 runRef13x132

namespace Ref13x132
def rule := Lift.literal 171 [11, 24, 37, 50, 63, 76, 77, 78, 81, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 99, 101, 104, 105, 117, 130, 143, 156, 169]
def split : Second.Split 11 := ⟨1,1,0,7,8,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(13,20),.north⟩
def schedule := 0xc00d00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00000000100200000100000100200300400000000000000000100000000100000000000100000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 172 schedule :=
  Lift.checked (k:=171) (rs:=[11, 24, 37, 50, 63, 76, 77, 78, 81, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 99, 101, 104, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=171) (rs:=[11, 24, 37, 50, 63, 76, 77, 78, 81, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 99, 101, 104, 105, 117, 130, 143, 156, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 172 schedule 5653 (start 21) gridRef13x132 := runRef13x132

theorem grid : Lift.gate 172 16 21 frame split 51585
    (Carrier.stop 172 schedule gridRef13x132) = true := by decide +kernel

theorem entered : Lift.Entry rule 51585 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-23,34,48⟩ 171 21 51585
    (Carrier.stop 172 schedule gridRef13x132) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 51585 ≤ 171 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 51585 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 76, 77, 78, 81, 83, 84, 85, 87, 88, 90, 91, 92, 93, 94, 99, 101, 104, 105]

theorem transferred : RawEntry witness split 51585 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 51585 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 51585 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=51585) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (51585+i)) 972 (2,2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=51585) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 171 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 51585 frame ∧
      Highway (fun i => orbit v (51585+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=171) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x132
