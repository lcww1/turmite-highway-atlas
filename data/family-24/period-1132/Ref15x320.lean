import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x320 179 0xe00000000100000100200300400000000000100200000000000100000100200300400000100000100000000100200000000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2248
#last_grid gridRef15x320 runRef15x320

namespace Ref15x320
def rule := Lift.literal 178 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 147, 150, 151, 153, 155, 160, 162, 163, 164, 167, 168, 169, 174, 176, 177]
def split : Second.Split 13 := ⟨9,1,1,1,10,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(19,-7),.east⟩
def schedule := 0xe00000000100000100200300400000000000100200000000000100000100200300400000100000100000000100200000000000000000000100000100000000100200000100200000100200300000000100200300000100000100200000000000000000100000000000000100000000100000100000100000100000100200300400500600000100000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 179 schedule :=
  Lift.checked (k:=178) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 147, 150, 151, 153, 155, 160, 162, 163, 164, 167, 168, 169, 174, 176, 177]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=178) (rs:=[13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 147, 150, 151, 153, 155, 160, 162, 163, 164, 167, 168, 169, 174, 176, 177]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 179 schedule 2248 (start 11) gridRef15x320 := runRef15x320

theorem grid : Lift.gate 179 20 11 frame split 29630
    (Carrier.stop 179 schedule gridRef15x320) = true := by decide +kernel

theorem entered : Lift.Entry rule 29630 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-15,34,33⟩ 178 11 29630
    (Carrier.stop 179 schedule gridRef15x320) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 29630 ≤ 178 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 29630 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 177 [13, 28, 43, 58, 73, 87, 88, 90, 97, 99, 101, 103, 105, 106, 108, 109, 110, 111, 113, 114, 115, 116, 117, 120, 122, 126, 127, 131, 134, 137, 138, 140, 142, 143, 144, 145, 146, 147, 150, 151, 153, 155, 160, 162, 163, 164, 167, 168, 169, 174, 176, 177]

theorem transferred : RawEntry witness split 29630 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 29630 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 29630 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=29630) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (29630+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=29630) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 178 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 29630 frame ∧
      Highway (fun i => orbit v (29630+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=178) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x320
