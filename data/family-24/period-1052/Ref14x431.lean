import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x431 241 0xd00e00000100000100200000100200000100200300000100200000000100000100000000000000000100000000100000000100200000000000000100000100200300400000000000100200300000100200300400500600000000000000000100000100000000000000000000100200000000000100000100200000000000000100200300400500000000000100000000000000100200300000000100000000100000000100000100200300400500000000000000100000000100000000000000100200300400500000000100000000000000100200300400500000000000100200300400500600000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 21 "" 16384 14144
#last_grid gridRef14x431 runRef14x431

namespace Ref14x431
def rule := Lift.literal 240 [12, 26, 40, 54, 68, 82, 83, 86, 93, 94, 95, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 130, 132, 133, 135, 136, 138, 139, 143, 144, 145, 146, 148, 149, 150, 156, 157, 158, 159, 162, 164, 165, 166, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 189, 193, 194, 195, 200, 202, 203, 204, 205, 208, 209, 211, 212, 214, 215, 216, 217, 218, 220, 222, 223, 226, 230, 233, 236, 238]
def split : Second.Split 12 := ⟨3,0,2,6,10,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-13,-20),.south⟩
def schedule := 0xd00e00000100000100200000100200000100200300000100200000000100000100000000000000000100000000100000000100200000000000000100000100200300400000000000100200300000100200300400500600000000000000000100000100000000000000000000100200000000000100000100200000000000000100200300400500000000000100000000000000100200300000000100000000100000000100000100200300400500000000000000100000000100000000000000100200300400500000000100000000000000100200300400500000000000100200300400500600000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[12, 26, 40, 54, 68, 82, 83, 86, 93, 94, 95, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 130, 132, 133, 135, 136, 138, 139, 143, 144, 145, 146, 148, 149, 150, 156, 157, 158, 159, 162, 164, 165, 166, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 189, 193, 194, 195, 200, 202, 203, 204, 205, 208, 209, 211, 212, 214, 215, 216, 217, 218, 220, 222, 223, 226, 230, 233, 236, 238]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=240) (rs:=[12, 26, 40, 54, 68, 82, 83, 86, 93, 94, 95, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 130, 132, 133, 135, 136, 138, 139, 143, 144, 145, 146, 148, 149, 150, 156, 157, 158, 159, 162, 164, 165, 166, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 189, 193, 194, 195, 200, 202, 203, 204, 205, 208, 209, 211, 212, 214, 215, 216, 217, 218, 220, 222, 223, 226, 230, 233, 236, 238]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 14144 (start 21) gridRef14x431 := runRef14x431

theorem grid : Lift.gate 241 14 21 frame split 86337
    (Carrier.stop 241 schedule gridRef14x431) = true := by decide +kernel

theorem entered : Lift.Entry rule 86337 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-22,32,52⟩ 240 21 86337
    (Carrier.stop 241 schedule gridRef14x431) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 86337 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 86337 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 238 [12, 26, 40, 54, 68, 82, 83, 86, 93, 94, 95, 101, 102, 103, 104, 106, 107, 113, 114, 115, 116, 118, 119, 121, 122, 123, 124, 130, 132, 133, 135, 136, 138, 139, 143, 144, 145, 146, 148, 149, 150, 156, 157, 158, 159, 162, 164, 165, 166, 169, 170, 171, 172, 173, 174, 176, 178, 179, 180, 181, 182, 189, 193, 194, 195, 200, 202, 203, 204, 205, 208, 209, 211, 212, 214, 215, 216, 217, 218, 220, 222, 223, 226, 230, 233, 236, 238]

theorem transferred : RawEntry witness split 86337 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 86337 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 86337 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=86337) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (86337+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=86337) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 86337 frame ∧
      Highway (fun i => orbit v (86337+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x431
