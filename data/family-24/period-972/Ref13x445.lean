import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x445 180 0xc00000100000100200000000100200300400000000100200000000000100000000000100000100000100200300400500000000100200000000000000100200000000000000000100000100000100200000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400000100200300400000000100000100000100000100000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 17 "" 16384 3674
#last_grid gridRef13x445 runRef13x445

namespace Ref13x445
def rule := Lift.literal 179 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 129, 131, 133, 134, 135, 136, 137, 140, 141, 142, 143, 146, 147, 153, 155, 157, 158, 159, 161, 162, 163, 166, 167, 172, 173, 176, 178]
def split : Second.Split 11 := ⟨3,7,1,5,2,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(21,-9),.east⟩
def schedule := 0xc00000100000100200000000100200300400000000100200000000000100000000000100000100000100200300400500000000100200000000000000100200000000000000000100000100000100200000100200300400500600700800000100200300400500600700800900a00b00c00000100200300400000100200300400000000100000100000100000100000100200300400000100000000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 180 schedule :=
  Lift.checked (k:=179) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 129, 131, 133, 134, 135, 136, 137, 140, 141, 142, 143, 146, 147, 153, 155, 157, 158, 159, 161, 162, 163, 166, 167, 172, 173, 176, 178]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=179) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 129, 131, 133, 134, 135, 136, 137, 140, 141, 142, 143, 146, 147, 153, 155, 157, 158, 159, 161, 162, 163, 166, 167, 172, 173, 176, 178]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 180 schedule 3674 (start 17) gridRef13x445 := runRef13x445

theorem grid : Lift.gate 180 18 17 frame split 38818
    (Carrier.stop 180 schedule gridRef13x445) = true := by decide +kernel

theorem entered : Lift.Entry rule 38818 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-15,39,31⟩ 179 17 38818
    (Carrier.stop 180 schedule gridRef13x445) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38818 ≤ 179 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38818 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 178 [11, 24, 37, 50, 63, 75, 76, 77, 78, 80, 85, 87, 89, 91, 93, 94, 99, 104, 117, 126, 129, 131, 133, 134, 135, 136, 137, 140, 141, 142, 143, 146, 147, 153, 155, 157, 158, 159, 161, 162, 163, 166, 167, 172, 173, 176, 178]

theorem transferred : RawEntry witness split 38818 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38818 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38818 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38818) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38818+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=38818) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 179 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38818 frame ∧
      Highway (fun i => orbit v (38818+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=179) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x445
