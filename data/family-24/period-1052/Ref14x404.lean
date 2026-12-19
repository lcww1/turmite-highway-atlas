import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x404 221 0xd00000100200000100000100000100000100000100200300400500000000100200300000100000000100000000100000100000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000100000000100200000000000100000000100200000100200300400500600700000000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 27 "" 16384 10180
#last_grid gridRef14x404 runRef14x404

namespace Ref14x404
def rule := Lift.literal 220 [12, 26, 40, 54, 68, 81, 82, 83, 86, 87, 95, 98, 99, 101, 102, 103, 106, 107, 109, 110, 123, 136, 149, 162, 175, 185, 186, 187, 189, 191, 192, 194, 195, 197, 201, 202, 208, 210, 212, 214, 216, 219]
def split : Second.Split 12 := ⟨2,9,1,7,1,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(25,-23),.east⟩
def schedule := 0xd00000100200000100000100000100000100000100200300400500000000100200300000100000000100000000100000100000000000100200300400500600700800900000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000000100000000100200000000000100000000100200000100200300400500600700000000100200000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 86, 87, 95, 98, 99, 101, 102, 103, 106, 107, 109, 110, 123, 136, 149, 162, 175, 185, 186, 187, 189, 191, 192, 194, 195, 197, 201, 202, 208, 210, 212, 214, 216, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=220) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 86, 87, 95, 98, 99, 101, 102, 103, 106, 107, 109, 110, 123, 136, 149, 162, 175, 185, 186, 187, 189, 191, 192, 194, 195, 197, 201, 202, 208, 210, 212, 214, 216, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 10180 (start 27) gridRef14x404 := runRef14x404

theorem grid : Lift.gate 221 19 27 frame split 94286
    (Carrier.stop 221 schedule gridRef14x404) = true := by decide +kernel

theorem entered : Lift.Entry rule 94286 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-23,-30,50,43⟩ 220 27 94286
    (Carrier.stop 221 schedule gridRef14x404) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 94286 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 94286 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [12, 26, 40, 54, 68, 81, 82, 83, 86, 87, 95, 98, 99, 101, 102, 103, 106, 107, 109, 110, 123, 136, 149, 162, 175, 185, 186, 187, 189, 191, 192, 194, 195, 197, 201, 202, 208, 210, 212, 214, 216, 219]

theorem transferred : RawEntry witness split 94286 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 94286 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 94286 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=94286) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (94286+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=94286) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 94286 frame ∧
      Highway (fun i => orbit v (94286+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x404
