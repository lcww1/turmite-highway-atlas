import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x011 200 0xc00000000100000000100200000100200000000100000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100000000100200300000100000000000100000000100200000100200000000100000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 27 "" 16384 9354
#last_grid gridRef13x011 runRef13x011

namespace Ref13x011
def rule := Lift.literal 199 [11, 24, 37, 50, 63, 75, 78, 79, 81, 82, 85, 88, 89, 91, 92, 93, 95, 99, 100, 102, 104, 117, 130, 143, 156, 169, 181, 184, 185, 187, 188, 191, 194, 195, 197, 198]
def split : Second.Split 11 := ⟨0,0,11,8,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-20),.south⟩
def schedule := 0xc00000000100000000100200000100200000000100000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100000100000000100200300000100000000000100000000100200000100200000000100000000100200000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[11, 24, 37, 50, 63, 75, 78, 79, 81, 82, 85, 88, 89, 91, 92, 93, 95, 99, 100, 102, 104, 117, 130, 143, 156, 169, 181, 184, 185, 187, 188, 191, 194, 195, 197, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=199) (rs:=[11, 24, 37, 50, 63, 75, 78, 79, 81, 82, 85, 88, 89, 91, 92, 93, 95, 99, 100, 102, 104, 117, 130, 143, 156, 169, 181, 184, 185, 187, 188, 191, 194, 195, 197, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 9354 (start 27) gridRef13x011 := runRef13x011

theorem grid : Lift.gate 200 14 27 frame split 83325
    (Carrier.stop 200 schedule gridRef13x011) = true := by decide +kernel

theorem entered : Lift.Entry rule 83325 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-22,50,53⟩ 199 27 83325
    (Carrier.stop 200 schedule gridRef13x011) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83325 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83325 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 105 [11, 24, 37, 50, 63, 75, 78, 79, 81, 82, 85, 88, 89, 91, 92, 93, 95, 99, 100, 102, 104]

theorem transferred : RawEntry witness split 83325 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83325 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83325 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=83325) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83325+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=83325) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83325 frame ∧
      Highway (fun i => orbit v (83325+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x011
