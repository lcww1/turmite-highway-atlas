import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x266 161 0xe00000100200300000000100000000000100200000000000000000100200000000000000000000000100200000000000100000000000100200000100200000000100000100200000100200300400000000100000000000100000000000100000100200000000000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 13 "" 16384 4213
#last_grid gridRef15x266 runRef15x266

namespace Ref15x266
def rule := Lift.literal 160 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 137, 138, 139, 140, 143, 144, 145, 146, 147, 150, 151, 152, 154, 155, 159]
def split : Second.Split 13 := ⟨9,4,13,1,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000100200300000000100000000000100200000000000000000100200000000000000000000000100200000000000100000000000100200000100200000000100000100200000100200300400000000100000000000100000000000100000100200000000000000100000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 161 schedule :=
  Lift.checked (k:=160) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 137, 138, 139, 140, 143, 144, 145, 146, 147, 150, 151, 152, 154, 155, 159]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=160) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 137, 138, 139, 140, 143, 144, 145, 146, 147, 150, 151, 152, 154, 155, 159]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 161 schedule 4213 (start 13) gridRef15x266 := runRef15x266

theorem grid : Lift.gate 161 13 13 frame split 46431
    (Carrier.stop 161 schedule gridRef15x266) = true := by decide +kernel

theorem entered : Lift.Entry rule 46431 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-9,-18,34,41⟩ 160 13 46431
    (Carrier.stop 161 schedule gridRef15x266) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46431 ≤ 160 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46431 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 159 [13, 28, 43, 58, 73, 87, 88, 89, 91, 92, 93, 94, 97, 99, 100, 101, 103, 104, 105, 107, 108, 113, 116, 118, 119, 122, 125, 126, 127, 129, 130, 131, 134, 135, 136, 137, 138, 139, 140, 143, 144, 145, 146, 147, 150, 151, 152, 154, 155, 159]

theorem transferred : RawEntry witness split 46431 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46431 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46431 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46431) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46431+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=46431) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 160 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46431 frame ∧
      Highway (fun i => orbit v (46431+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=160) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x266
