import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x180 230 0xd00e00000000000000000000100000000000000100200300400500000000000000000100200000000000000000000100000100200000000000100200300400000000100000000100000100000100000000100000100200300400500600000000100200000100200000000000000100000000000100200000000000000000000000000000000000100000100200300000100000100000100000000000100200300400500000000100200300400000000000000100000100200300400500600000000100000100000000000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 5774
#last_grid gridRef14x180 runRef14x180

namespace Ref14x180
def rule := Lift.literal 229 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 96, 97, 99, 101, 102, 109, 111, 112, 113, 114, 119, 120, 126, 127, 128, 130, 132, 134, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 153, 154, 155, 157, 158, 159, 160, 163, 166, 167, 174, 176, 177, 179, 181, 183, 184, 186, 187, 192, 193, 194, 197, 199, 200, 201, 202, 203, 204, 207, 208, 209, 210, 211, 217, 218, 219, 220, 222, 223, 224, 225, 226, 227]
def split : Second.Split 12 := ⟨8,8,1,1,2,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-19),.east⟩
def schedule := 0xd00e00000000000000000000100000000000000100200300400500000000000000000100200000000000000000000100000100200000000000100200300400000000100000000100000100000100000000100000100200300400500600000000100200000100200000000000000100000000000100200000000000000000000000000000000000100000100200300000100000100000100000000000100200300400500000000100200300400000000000000100000100200300400500600000000100000100000000000100200000100200300400000100200300000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 230 schedule :=
  Lift.checked (k:=229) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 96, 97, 99, 101, 102, 109, 111, 112, 113, 114, 119, 120, 126, 127, 128, 130, 132, 134, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 153, 154, 155, 157, 158, 159, 160, 163, 166, 167, 174, 176, 177, 179, 181, 183, 184, 186, 187, 192, 193, 194, 197, 199, 200, 201, 202, 203, 204, 207, 208, 209, 210, 211, 217, 218, 219, 220, 222, 223, 224, 225, 226, 227]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=229) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 96, 97, 99, 101, 102, 109, 111, 112, 113, 114, 119, 120, 126, 127, 128, 130, 132, 134, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 153, 154, 155, 157, 158, 159, 160, 163, 166, 167, 174, 176, 177, 179, 181, 183, 184, 186, 187, 192, 193, 194, 197, 199, 200, 201, 202, 203, 204, 207, 208, 209, 210, 211, 217, 218, 219, 220, 222, 223, 224, 225, 226, 227]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 230 schedule 5774 (start 17) gridRef14x180 := runRef14x180

theorem grid : Lift.gate 230 15 17 frame split 44174
    (Carrier.stop 230 schedule gridRef14x180) = true := by decide +kernel

theorem entered : Lift.Entry rule 44174 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-22,33,33⟩ 229 17 44174
    (Carrier.stop 230 schedule gridRef14x180) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 44174 ≤ 229 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 44174 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 227 [12, 26, 40, 54, 68, 81, 82, 83, 87, 92, 95, 96, 97, 99, 101, 102, 109, 111, 112, 113, 114, 119, 120, 126, 127, 128, 130, 132, 134, 138, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 153, 154, 155, 157, 158, 159, 160, 163, 166, 167, 174, 176, 177, 179, 181, 183, 184, 186, 187, 192, 193, 194, 197, 199, 200, 201, 202, 203, 204, 207, 208, 209, 210, 211, 217, 218, 219, 220, 222, 223, 224, 225, 226, 227]

theorem transferred : RawEntry witness split 44174 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 44174 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 44174 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=44174) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (44174+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=44174) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 229 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 44174 frame ∧
      Highway (fun i => orbit v (44174+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=229) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x180
