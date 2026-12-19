import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x142 171 0xe00000000000100200000100200300000000000000100000000000000100200300000000100000100000000000000100200000000100000000100000000000000000000000100200000000100200300000000000000100200300400500600700800900a00b00000100200000100200300000000000000000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 11 "" 16384 2054
#last_grid gridRef15x142 runRef15x142

namespace Ref15x142
def rule := Lift.literal 170 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 114, 115, 116, 117, 121, 122, 125, 126, 127, 128, 129, 130, 131, 133, 134, 136, 137, 140, 141, 142, 143, 145, 147, 148, 152, 153, 154, 155, 157, 158, 159, 160, 164, 167, 168, 169]
def split : Second.Split 13 := ⟨10,1,11,0,10,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(1,-16),.south⟩
def schedule := 0xe00000000000100200000100200300000000000000100000000000000100200300000000100000100000000000000100200000000100000000100000000000000000000000100200000000100200300000000000000100200300400500600700800900a00b00000100200000100200300000000000000000000000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 171 schedule :=
  Lift.checked (k:=170) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 114, 115, 116, 117, 121, 122, 125, 126, 127, 128, 129, 130, 131, 133, 134, 136, 137, 140, 141, 142, 143, 145, 147, 148, 152, 153, 154, 155, 157, 158, 159, 160, 164, 167, 168, 169]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=170) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 114, 115, 116, 117, 121, 122, 125, 126, 127, 128, 129, 130, 131, 133, 134, 136, 137, 140, 141, 142, 143, 145, 147, 148, 152, 153, 154, 155, 157, 158, 159, 160, 164, 167, 168, 169]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 171 schedule 2054 (start 11) gridRef15x142 := runRef15x142

theorem grid : Lift.gate 171 13 11 frame split 23329
    (Carrier.stop 171 schedule gridRef15x142) = true := by decide +kernel

theorem entered : Lift.Entry rule 23329 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-7,-17,27,28⟩ 170 11 23329
    (Carrier.stop 171 schedule gridRef15x142) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 23329 ≤ 170 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 23329 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 169 [13, 28, 43, 58, 73, 87, 88, 89, 90, 91, 92, 93, 94, 95, 99, 102, 114, 115, 116, 117, 121, 122, 125, 126, 127, 128, 129, 130, 131, 133, 134, 136, 137, 140, 141, 142, 143, 145, 147, 148, 152, 153, 154, 155, 157, 158, 159, 160, 164, 167, 168, 169]

theorem transferred : RawEntry witness split 23329 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 23329 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 23329 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=23329) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (23329+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=23329) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 170 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 23329 frame ∧
      Highway (fun i => orbit v (23329+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=170) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x142
