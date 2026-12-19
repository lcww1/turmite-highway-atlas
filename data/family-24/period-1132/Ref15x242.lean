import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x242 175 0xe00000000100000100000000100000000000100200000000000100200300400000000100200300000100000000100000100200300000100000000000100000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 4592
#last_grid gridRef15x242 runRef15x242

namespace Ref15x242
def rule := Lift.literal 174 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 135, 136, 137, 139, 143, 145, 146, 148, 152, 153, 158, 159, 160, 163, 164, 165, 167, 168, 170, 172, 173]
def split : Second.Split 13 := ⟨9,6,9,1,5,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-3,-14),.south⟩
def schedule := 0xe00000000100000100000000100000000000100200000000000100200300400000000100200300000100000000100000100200300000100000000000100000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 175 schedule :=
  Lift.checked (k:=174) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 135, 136, 137, 139, 143, 145, 146, 148, 152, 153, 158, 159, 160, 163, 164, 165, 167, 168, 170, 172, 173]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=174) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 135, 136, 137, 139, 143, 145, 146, 148, 152, 153, 158, 159, 160, 163, 164, 165, 167, 168, 170, 172, 173]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 175 schedule 4592 (start 14) gridRef15x242 := runRef15x242

theorem grid : Lift.gate 175 13 14 frame split 39961
    (Carrier.stop 175 schedule gridRef15x242) = true := by decide +kernel

theorem entered : Lift.Entry rule 39961 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-15,33,30⟩ 174 14 39961
    (Carrier.stop 175 schedule gridRef15x242) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 39961 ≤ 174 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 39961 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 173 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 135, 136, 137, 139, 143, 145, 146, 148, 152, 153, 158, 159, 160, 163, 164, 165, 167, 168, 170, 172, 173]

theorem transferred : RawEntry witness split 39961 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 39961 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 39961 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=39961) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (39961+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=39961) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 174 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 39961 frame ∧
      Highway (fun i => orbit v (39961+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=174) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x242
