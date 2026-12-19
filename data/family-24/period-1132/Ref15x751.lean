import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x751 197 0xe00000100200000100200300000100200300400500000100000000100200300400000000100000100200300400000100000100000100000000000100000000100200000000000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 6558
#last_grid gridRef15x751 runRef15x751

namespace Ref15x751
def rule := Lift.literal 196 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 162, 164, 166, 171, 173, 174, 179, 180, 182, 188, 192, 195]
def split : Second.Split 13 := ⟨4,5,9,6,6,4,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,-18),.south⟩
def schedule := 0xe00000100200000100200300000100200300400500000100000000100200300400000000100000100200300400000100000100000100000000000100000000100200000000000100200000100200000000100200000000100000100000000000000100000100200000000000000100200000100000100200000000000100000100000000100000000100000100000000000000100200300400000000100200000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 197 schedule :=
  Lift.checked (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 162, 164, 166, 171, 173, 174, 179, 180, 182, 188, 192, 195]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=196) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 162, 164, 166, 171, 173, 174, 179, 180, 182, 188, 192, 195]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 197 schedule 6558 (start 14) gridRef15x751 := runRef15x751

theorem grid : Lift.gate 197 13 14 frame split 47189
    (Carrier.stop 197 schedule gridRef15x751) = true := by decide +kernel

theorem entered : Lift.Entry rule 47189 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-19,33,34⟩ 196 14 47189
    (Carrier.stop 197 schedule gridRef15x751) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 47189 ≤ 196 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 47189 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 195 [13, 28, 43, 58, 73, 87, 88, 89, 90, 93, 94, 99, 100, 101, 102, 104, 106, 107, 109, 110, 112, 114, 115, 116, 119, 121, 124, 125, 126, 127, 130, 132, 133, 134, 135, 137, 139, 140, 143, 144, 147, 150, 151, 152, 155, 156, 158, 159, 160, 162, 164, 166, 171, 173, 174, 179, 180, 182, 188, 192, 195]

theorem transferred : RawEntry witness split 47189 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 47189 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 47189 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=47189) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (47189+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=47189) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 196 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 47189 frame ∧
      Highway (fun i => orbit v (47189+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=196) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x751
