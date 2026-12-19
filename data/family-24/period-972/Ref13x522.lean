import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x522 217 0xc00d00e00f00000000100200000100200000000000100000000000000000000000000000100000000100200000100000100200300400000000000000100200000000000100200300000100200000000000100200000100000000100000100000100200300000000000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 20 "" 16384 15713
#last_grid gridRef13x522 runRef13x522

namespace Ref13x522
def rule := Lift.literal 216 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 179, 180, 185, 187, 190, 191, 193, 194, 195, 196, 197, 198, 199, 200, 201, 203, 204, 205, 208, 211, 212]
def split : Second.Split 11 := ⟨4,6,5,4,3,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00d00e00f00000000100200000100200000000000100000000000000000000000000000100000000100200000100000100200300400000000000000100200000000000100200300000100200000000000100200000100000000100000100000100200300000000000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 217 schedule :=
  Lift.checked (k:=216) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 179, 180, 185, 187, 190, 191, 193, 194, 195, 196, 197, 198, 199, 200, 201, 203, 204, 205, 208, 211, 212]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=216) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 179, 180, 185, 187, 190, 191, 193, 194, 195, 196, 197, 198, 199, 200, 201, 203, 204, 205, 208, 211, 212]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 217 schedule 15713 (start 20) gridRef13x522 := runRef13x522

theorem grid : Lift.gate 217 14 20 frame split 82131
    (Carrier.stop 217 schedule gridRef13x522) = true := by decide +kernel

theorem entered : Lift.Entry rule 82131 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-21,44,46⟩ 216 20 82131
    (Carrier.stop 217 schedule gridRef13x522) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 82131 ≤ 216 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 82131 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 212 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 179, 180, 185, 187, 190, 191, 193, 194, 195, 196, 197, 198, 199, 200, 201, 203, 204, 205, 208, 211, 212]

theorem transferred : RawEntry witness split 82131 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 82131 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 82131 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=82131) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (82131+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=82131) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 216 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 82131 frame ∧
      Highway (fun i => orbit v (82131+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=216) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x522
