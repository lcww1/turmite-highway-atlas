import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x166 237 0xe00f00000100200300400500000100000100000100000100000100000100200300400500000000100000100000000000100000000000100000100200300000000000000000100200000000000000100000000100200300400500000000000000100200300400500600000100200300400500000000100200000000100200300400500600700800900000100200300400500600700800900a00b00c00000000000100000000100200300000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 22 "" 16384 10845
#last_grid gridRef15x166 runRef15x166

namespace Ref15x166
def rule := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 89, 94, 95, 102, 104, 108, 110, 115, 116, 120, 123, 127, 128, 130, 131, 132, 145, 155, 156, 159, 160, 166, 173, 174, 175, 176, 182, 183, 185, 186, 187, 188, 191, 192, 193, 194, 195, 199, 201, 202, 203, 205, 206, 207, 209, 211, 212, 218, 220, 222, 224, 226, 228, 234]
def split : Second.Split 13 := ⟨0,11,12,10,0,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(18,-20),.east⟩
def schedule := 0xe00f00000100200300400500000100000100000100000100000100000100200300400500000000100000100000000000100000000000100000100200300000000000000000100200000000000000100000000100200300400500000000000000100200300400500600000100200300400500000000100200000000100200300400500600700800900000100200300400500600700800900a00b00c00000000000100000000100200300000100200000100200300000000100200300400000100000100200300000100000100200300400500600000000100200300400000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 94, 95, 102, 104, 108, 110, 115, 116, 120, 123, 127, 128, 130, 131, 132, 145, 155, 156, 159, 160, 166, 173, 174, 175, 176, 182, 183, 185, 186, 187, 188, 191, 192, 193, 194, 195, 199, 201, 202, 203, 205, 206, 207, 209, 211, 212, 218, 220, 222, 224, 226, 228, 234]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 94, 95, 102, 104, 108, 110, 115, 116, 120, 123, 127, 128, 130, 131, 132, 145, 155, 156, 159, 160, 166, 173, 174, 175, 176, 182, 183, 185, 186, 187, 188, 191, 192, 193, 194, 195, 199, 201, 202, 203, 205, 206, 207, 209, 211, 212, 218, 220, 222, 224, 226, 228, 234]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 10845 (start 22) gridRef15x166 := runRef15x166

theorem grid : Lift.gate 237 19 22 frame split 90056
    (Carrier.stop 237 schedule gridRef15x166) = true := by decide +kernel

theorem entered : Lift.Entry rule 90056 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-18,-27,38,46⟩ 236 22 90056
    (Carrier.stop 237 schedule gridRef15x166) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 90056 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 90056 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 234 [13, 28, 43, 58, 73, 87, 88, 89, 94, 95, 102, 104, 108, 110, 115, 116, 120, 123, 127, 128, 130, 131, 132, 145, 155, 156, 159, 160, 166, 173, 174, 175, 176, 182, 183, 185, 186, 187, 188, 191, 192, 193, 194, 195, 199, 201, 202, 203, 205, 206, 207, 209, 211, 212, 218, 220, 222, 224, 226, 228, 234]

theorem transferred : RawEntry witness split 90056 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 90056 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 90056 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=90056) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (90056+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=90056) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 90056 frame ∧
      Highway (fun i => orbit v (90056+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x166
