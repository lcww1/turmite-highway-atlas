import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x377 195 0xe00000000100200300400000000000000000000000000000000000100200300400000100000100000000100200000100000100200300400500000000000100200000100000100200000100200000000100000100000100000000100200300000000000100000000100000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 14 "" 16384 4797
#last_grid gridRef15x377 runRef15x377

namespace Ref15x377
def rule := Lift.literal 194 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 129, 130, 131, 135, 136, 138, 140, 142, 143, 146, 149, 151, 154, 155, 156, 162, 164, 167, 168, 170, 172, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 192, 193]
def split : Second.Split 13 := ⟨2,2,13,8,9,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(0,-17),.south⟩
def schedule := 0xe00000000100200300400000000000000000000000000000000000100200300400000100000100000000100200000100000100200300400500000000000100200000100000100200000100200000000100000100000100000000100200300000000000100000000100000000100000000100000000100000100200300400500600000100000100200300400500000100000100200300400000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 129, 130, 131, 135, 136, 138, 140, 142, 143, 146, 149, 151, 154, 155, 156, 162, 164, 167, 168, 170, 172, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 192, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=194) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 129, 130, 131, 135, 136, 138, 140, 142, 143, 146, 149, 151, 154, 155, 156, 162, 164, 167, 168, 170, 172, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 192, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 4797 (start 14) gridRef15x377 := runRef15x377

theorem grid : Lift.gate 195 13 14 frame split 43947
    (Carrier.stop 195 schedule gridRef15x377) = true := by decide +kernel

theorem entered : Lift.Entry rule 43947 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-10,-18,33,35⟩ 194 14 43947
    (Carrier.stop 195 schedule gridRef15x377) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 43947 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 43947 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [13, 28, 43, 58, 73, 87, 88, 89, 93, 98, 100, 106, 108, 115, 117, 118, 120, 121, 123, 124, 126, 127, 129, 130, 131, 135, 136, 138, 140, 142, 143, 146, 149, 151, 154, 155, 156, 162, 164, 167, 168, 170, 172, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 192, 193]

theorem transferred : RawEntry witness split 43947 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 43947 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 43947 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=43947) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (43947+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=43947) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 43947 frame ∧
      Highway (fun i => orbit v (43947+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x377
