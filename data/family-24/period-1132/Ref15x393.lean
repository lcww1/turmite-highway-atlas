import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x393 237 0xe00000100200000100200300400000000000000000100200300400000100200000100000000000100000000000000000100000000100000100200000100200300000000000000000100200000100200000100000100000000000000100200300000100200000000000000100200000000100000100200300000100000000000100000000000000000000000000100000000100000100000100000100200000100200000000000000000000000100200300400000100200000100200000000000000000100000100000000000000000100200000000100000100000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 8377
#last_grid gridRef15x393 runRef15x393

namespace Ref15x393
def rule := Lift.literal 236 [13, 28, 43, 58, 73, 89, 91, 93, 95, 96, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 114, 117, 122, 123, 124, 125, 126, 127, 128, 131, 134, 136, 138, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 156, 160, 162, 163, 166, 167, 168, 169, 172, 176, 177, 178, 179, 181, 183, 186, 189, 190, 191, 192, 193, 197, 200, 202, 203, 205, 206, 207, 208, 209, 211, 212, 213, 215, 218, 223, 224, 225, 226, 227, 232, 235]
def split : Second.Split 13 := ⟨2,4,1,8,7,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-15,1),.west⟩
def schedule := 0xe00000100200000100200300400000000000000000100200300400000100200000100000000000100000000000000000100000000100000100200000100200300000000000000000100200000100200000100000100000000000000100200300000100200000000000000100200000000100000100200300000100000000000100000000000000000000000000100000000100000100000100000100200000100200000000000000000000000100200300400000100200000100200000000000000000100000100000000000000000100200000000100000100000100000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[13, 28, 43, 58, 73, 89, 91, 93, 95, 96, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 114, 117, 122, 123, 124, 125, 126, 127, 128, 131, 134, 136, 138, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 156, 160, 162, 163, 166, 167, 168, 169, 172, 176, 177, 178, 179, 181, 183, 186, 189, 190, 191, 192, 193, 197, 200, 202, 203, 205, 206, 207, 208, 209, 211, 212, 213, 215, 218, 223, 224, 225, 226, 227, 232, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=236) (rs:=[13, 28, 43, 58, 73, 89, 91, 93, 95, 96, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 114, 117, 122, 123, 124, 125, 126, 127, 128, 131, 134, 136, 138, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 156, 160, 162, 163, 166, 167, 168, 169, 172, 176, 177, 178, 179, 181, 183, 186, 189, 190, 191, 192, 193, 197, 200, 202, 203, 205, 206, 207, 208, 209, 211, 212, 213, 215, 218, 223, 224, 225, 226, 227, 232, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 8377 (start 21) gridRef15x393 := runRef15x393

theorem grid : Lift.gate 237 28 21 frame split 64558
    (Carrier.stop 237 schedule gridRef15x393) = true := by decide +kernel

theorem entered : Lift.Entry rule 64558 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-19,42,37⟩ 236 21 64558
    (Carrier.stop 237 schedule gridRef15x393) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 64558 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 64558 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [13, 28, 43, 58, 73, 89, 91, 93, 95, 96, 99, 100, 101, 102, 103, 105, 107, 108, 109, 110, 111, 114, 117, 122, 123, 124, 125, 126, 127, 128, 131, 134, 136, 138, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 152, 153, 154, 156, 160, 162, 163, 166, 167, 168, 169, 172, 176, 177, 178, 179, 181, 183, 186, 189, 190, 191, 192, 193, 197, 200, 202, 203, 205, 206, 207, 208, 209, 211, 212, 213, 215, 218, 223, 224, 225, 226, 227, 232, 235]

theorem transferred : RawEntry witness split 64558 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 64558 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 64558 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=64558) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (64558+i)) 1132 (-2,2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=64558) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 64558 frame ∧
      Highway (fun i => orbit v (64558+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x393
