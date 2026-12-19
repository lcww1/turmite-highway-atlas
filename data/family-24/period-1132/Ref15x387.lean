import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x387 226 0xe00f00000100200300400500000000100200300000000100200300000000100200000000100000100200300400000000100000000000100200300400500000000000000100200300400000100000000100000100200000000000000000100200300000100200300000000100000100000000100000000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 15 "" 16384 10339
#last_grid gridRef15x387 runRef15x387

namespace Ref15x387
def rule := Lift.literal 225 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 148, 150, 151, 153, 155, 156, 160, 164, 165, 166, 167, 168, 171, 173, 174, 176, 181, 182, 183, 184, 190, 191, 192, 194, 195, 200, 202, 203, 206, 207, 211, 212, 216, 217, 223]
def split : Second.Split 13 := ⟨8,8,4,2,3,9,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xe00f00000100200300400500000000100200300000000100200300000000100200000000100000100200300400000000100000000000100200300400500000000000000100200300400000100000000100000100200000000000000000100200300000100200300000000100000100000000100000000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 226 schedule :=
  Lift.checked (k:=225) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 148, 150, 151, 153, 155, 156, 160, 164, 165, 166, 167, 168, 171, 173, 174, 176, 181, 182, 183, 184, 190, 191, 192, 194, 195, 200, 202, 203, 206, 207, 211, 212, 216, 217, 223]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=225) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 148, 150, 151, 153, 155, 156, 160, 164, 165, 166, 167, 168, 171, 173, 174, 176, 181, 182, 183, 184, 190, 191, 192, 194, 195, 200, 202, 203, 206, 207, 211, 212, 216, 217, 223]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 226 schedule 10339 (start 15) gridRef15x387 := runRef15x387

theorem grid : Lift.gate 226 17 15 frame split 72783
    (Carrier.stop 226 schedule gridRef15x387) = true := by decide +kernel

theorem entered : Lift.Entry rule 72783 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-11,-20,44,36⟩ 225 15 72783
    (Carrier.stop 226 schedule gridRef15x387) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 72783 ≤ 225 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 72783 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 223 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 148, 150, 151, 153, 155, 156, 160, 164, 165, 166, 167, 168, 171, 173, 174, 176, 181, 182, 183, 184, 190, 191, 192, 194, 195, 200, 202, 203, 206, 207, 211, 212, 216, 217, 223]

theorem transferred : RawEntry witness split 72783 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 72783 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 72783 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=72783) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (72783+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=72783) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 225 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 72783 frame ∧
      Highway (fun i => orbit v (72783+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=225) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x387
