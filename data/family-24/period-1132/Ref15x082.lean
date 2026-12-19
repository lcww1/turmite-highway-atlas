import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x082 190 0xe00000100200000000000000100200300400000000100200000000100200000100000100200300400000100000000100000100000100200000000000100200000100200300000000000100000100000000100200000100200000000100000100000000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 21 "" 16384 7309
#last_grid gridRef15x082 runRef15x082

namespace Ref15x082
def rule := Lift.literal 189 [13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 127, 129, 130, 133, 136, 137, 139, 141, 142, 143, 147, 150, 151, 152, 155, 157, 159, 160, 162, 167, 169, 172, 173, 176, 177, 182, 183, 184, 185, 188]
def split : Second.Split 13 := ⟨10,6,1,0,5,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-14,-15),.south⟩
def schedule := 0xe00000100200000000000000100200300400000000100200000000100200000100000100200300400000100000000100000100000100200000000000100200000100200300000000000100000100000000100200000100200000000100000100000000000000100000100000100000100200300400500000000000000000100000000100200000100200000000100200300400000000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 190 schedule :=
  Lift.checked (k:=189) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 127, 129, 130, 133, 136, 137, 139, 141, 142, 143, 147, 150, 151, 152, 155, 157, 159, 160, 162, 167, 169, 172, 173, 176, 177, 182, 183, 184, 185, 188]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=189) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 127, 129, 130, 133, 136, 137, 139, 141, 142, 143, 147, 150, 151, 152, 155, 157, 159, 160, 162, 167, 169, 172, 173, 176, 177, 182, 183, 184, 185, 188]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 190 schedule 7309 (start 21) gridRef15x082 := runRef15x082

theorem grid : Lift.gate 190 13 21 frame split 63947
    (Carrier.stop 190 schedule gridRef15x082) = true := by decide +kernel

theorem entered : Lift.Entry rule 63947 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-17,-16,42,37⟩ 189 21 63947
    (Carrier.stop 190 schedule gridRef15x082) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 63947 ≤ 189 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 63947 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 188 [13, 28, 43, 58, 73, 88, 89, 90, 91, 96, 97, 100, 103, 104, 106, 107, 108, 109, 110, 116, 118, 120, 122, 123, 124, 125, 127, 129, 130, 133, 136, 137, 139, 141, 142, 143, 147, 150, 151, 152, 155, 157, 159, 160, 162, 167, 169, 172, 173, 176, 177, 182, 183, 184, 185, 188]

theorem transferred : RawEntry witness split 63947 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 63947 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 63947 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=63947) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (63947+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=63947) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 189 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 63947 frame ∧
      Highway (fun i => orbit v (63947+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=189) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x082
