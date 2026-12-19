import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x301 242 0xd00e00f00000000100200300400500600700000000000000000000100000100200000000000100200000100200300000100000100200000000100200000100200000000100200000000000000100200000100000100000000100200300400000000100200000100200300000100000100000000100200000000100000000000100000000000000100200300000000100200300400500600700000000100200000000000000000100200000000000100000000100200300000000100200000000000000000000000100000100200000100000000100000100200000100000100000100200300000000000100000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 18286
#last_grid gridRef14x301 runRef14x301

namespace Ref14x301
def rule := Lift.literal 241 [12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 201, 204, 205, 208, 210, 214, 217, 218, 219, 222, 224, 225, 226, 227, 228, 229, 237, 238]
def split : Second.Split 12 := ⟨7,9,10,2,1,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-8,20),.west⟩
def schedule := 0xd00e00f00000000100200300400500600700000000000000000000100000100200000000000100200000100200300000100000100200000000100200000100200000000100200000000000000100200000100000100000000100200300400000000100200000100200300000100000100000000100200000000100000000000100000000000000100200300000000100200300400500600700000000100200000000000000000100200000000000100000000100200300000000100200000000000000000000000100000100200000100000000100000100200000100000100000100200300000000000100000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 201, 204, 205, 208, 210, 214, 217, 218, 219, 222, 224, 225, 226, 227, 228, 229, 237, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=241) (rs:=[12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 201, 204, 205, 208, 210, 214, 217, 218, 219, 222, 224, 225, 226, 227, 228, 229, 237, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 18286 (start 28) gridRef14x301 := runRef14x301

theorem grid : Lift.gate 242 15 28 frame split 105232
    (Carrier.stop 242 schedule gridRef14x301) = true := by decide +kernel

theorem entered : Lift.Entry rule 105232 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-28,44,52⟩ 241 28 105232
    (Carrier.stop 242 schedule gridRef14x301) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 105232 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 105232 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 197, 198, 201, 204, 205, 208, 210, 214, 217, 218, 219, 222, 224, 225, 226, 227, 228, 229, 237, 238]

theorem transferred : RawEntry witness split 105232 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 105232 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 105232 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=105232) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (105232+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=105232) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 105232 frame ∧
      Highway (fun i => orbit v (105232+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x301
