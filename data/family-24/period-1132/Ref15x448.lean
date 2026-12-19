import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x448 171 0xe00000000100000100200300000000000000100200000100200300400000000100000100000100000100200300400000100200000100200300000000100000000000100200300000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 24 "" 16384 3402
#last_grid gridRef15x448 runRef15x448

namespace Ref15x448
def rule := Lift.literal 170 [13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 123, 127, 128, 129, 131, 132, 136, 139, 144, 146, 148, 150, 151, 156, 159, 160, 161, 162, 166, 168, 169]
def split : Second.Split 13 := ⟨8,3,13,2,8,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,-6),.south⟩
def schedule := 0xe00000000100000100200300000000000000100200000100200300400000000100000100000100000100200300400000100200000100200300000000100000000000100200300000000000100200300400000000000100000000000000000000000100000000000100200000000100000000100000100000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 123, 127, 128, 129, 131, 132, 136, 139, 144, 146, 148, 150, 151, 156, 159, 160, 161, 162, 166, 168, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=170) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 123, 127, 128, 129, 131, 132, 136, 139, 144, 146, 148, 150, 151, 156, 159, 160, 161, 162, 166, 168, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 3402 (start 24) gridRef15x448 := runRef15x448

theorem grid : Lift.gate 171 18 24 frame split 30745
    (Carrier.stop 171 schedule gridRef15x448) = true := by decide +kernel

theorem entered : Lift.Entry rule 30745 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-20,-12,32,27⟩ 170 24 30745
    (Carrier.stop 171 schedule gridRef15x448) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 30745 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 30745 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [13, 28, 43, 58, 73, 87, 88, 91, 93, 95, 96, 98, 99, 102, 103, 104, 106, 107, 108, 109, 110, 111, 112, 114, 115, 116, 121, 122, 123, 127, 128, 129, 131, 132, 136, 139, 144, 146, 148, 150, 151, 156, 159, 160, 161, 162, 166, 168, 169]

theorem transferred : RawEntry witness split 30745 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 30745 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 30745 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30745) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (30745+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=30745) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 30745 frame ∧
      Highway (fun i => orbit v (30745+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x448
