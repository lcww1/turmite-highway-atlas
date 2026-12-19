import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x299 166 0xd00e00000000000000100200000100000000000100000100000100000000000000000000100200300400500000100200000000100000000100200300400500600000100200000000000100200000000100000100000100200300000100000000100200300000000100000100200000000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 17 "" 16384 2857
#last_grid gridRef14x299 runRef14x299

namespace Ref14x299
def rule := Lift.literal 165 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 92, 95, 97, 98, 102, 103, 105, 109, 111, 113, 114, 117, 118, 119, 122, 129, 130, 132, 133, 136, 142, 143, 144, 145, 146, 147, 149, 151, 153, 154, 155, 157, 160, 161, 162, 163]
def split : Second.Split 12 := ⟨7,9,12,2,1,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xd00e00000000000000100200000100000000000100000100000100000000000000000000100200300400500000100200000000100000000100200300400500600000100200000000000100200000000100000100000100200300000100000000100200300000000100000100200000000000100200300400500600000000000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 166 schedule :=
  Lift.checked (k:=165) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 92, 95, 97, 98, 102, 103, 105, 109, 111, 113, 114, 117, 118, 119, 122, 129, 130, 132, 133, 136, 142, 143, 144, 145, 146, 147, 149, 151, 153, 154, 155, 157, 160, 161, 162, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=165) (rs:=[12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 92, 95, 97, 98, 102, 103, 105, 109, 111, 113, 114, 117, 118, 119, 122, 129, 130, 132, 133, 136, 142, 143, 144, 145, 146, 147, 149, 151, 153, 154, 155, 157, 160, 161, 162, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 166 schedule 2857 (start 17) gridRef14x299 := runRef14x299

theorem grid : Lift.gate 166 14 17 frame split 34507
    (Carrier.stop 166 schedule gridRef14x299) = true := by decide +kernel

theorem entered : Lift.Entry rule 34507 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-19,35,30⟩ 165 17 34507
    (Carrier.stop 166 schedule gridRef14x299) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 34507 ≤ 165 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 34507 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [12, 26, 40, 54, 68, 81, 82, 83, 90, 91, 92, 95, 97, 98, 102, 103, 105, 109, 111, 113, 114, 117, 118, 119, 122, 129, 130, 132, 133, 136, 142, 143, 144, 145, 146, 147, 149, 151, 153, 154, 155, 157, 160, 161, 162, 163]

theorem transferred : RawEntry witness split 34507 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 34507 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 34507 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34507) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (34507+i)) 1052 (-2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=34507) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 165 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 34507 frame ∧
      Highway (fun i => orbit v (34507+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=165) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x299
