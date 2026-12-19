import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x209 207 0xc00d00e00000000000100200300400500000000000100000000000100200300000100200300400000000000000100200000000000100200300000100200000000000100200000100000000100000100000100200300000000000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 19 "" 16384 11087
#last_grid gridRef13x209 runRef13x209

namespace Ref13x209
def rule := Lift.literal 206 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 179, 180, 185, 189, 190, 191, 193, 194, 195, 201, 202, 203]
def split : Second.Split 11 := ⟨1,7,5,7,2,6,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-2,-19),.south⟩
def schedule := 0xc00d00e00000000000100200300400500000000000100000000000100200300000100200300400000000000000100200000000000100200300000100200000000000100200000100000000100000100000100200300000000000000000100000000100200300000000100000000100200300000100000100000100200000100000000000100200000000000000000100000100200000000000100200000000000000100000100000000100000000000100000100200300400000100000100200000100000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 207 schedule :=
  Lift.checked (k:=206) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 179, 180, 185, 189, 190, 191, 193, 194, 195, 201, 202, 203]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=206) (rs:=[11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 179, 180, 185, 189, 190, 191, 193, 194, 195, 201, 202, 203]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 207 schedule 11087 (start 19) gridRef13x209 := runRef13x209

theorem grid : Lift.gate 207 13 19 frame split 60115
    (Carrier.stop 207 schedule gridRef13x209) = true := by decide +kernel

theorem entered : Lift.Entry rule 60115 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-15,-20,43,34⟩ 206 19 60115
    (Carrier.stop 207 schedule gridRef13x209) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60115 ≤ 206 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60115 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 203 [11, 24, 37, 50, 63, 75, 76, 78, 81, 83, 88, 90, 91, 92, 94, 95, 97, 99, 100, 101, 102, 105, 106, 107, 110, 112, 113, 114, 115, 116, 119, 120, 121, 123, 126, 128, 130, 134, 135, 137, 138, 142, 143, 145, 146, 147, 148, 149, 153, 155, 157, 158, 160, 163, 164, 165, 168, 172, 173, 174, 177, 178, 179, 180, 185, 189, 190, 191, 193, 194, 195, 201, 202, 203]

theorem transferred : RawEntry witness split 60115 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60115 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60115 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=60115) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60115+i)) 972 (-2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=60115) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 206 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60115 frame ∧
      Highway (fun i => orbit v (60115+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=206) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x209
