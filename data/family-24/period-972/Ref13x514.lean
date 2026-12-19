import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef13x514 200 0xc00000100200000100200300000000100200300000100000000100000000100200300000100000000100000000100200300000000000000100200300000100200300000000000100200300000000100000000100200000000000000100200300400500000000100000100200000100200300400500600700800900000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b 12 "" 16384 6347
#last_grid gridRef13x514 runRef13x514

namespace Ref13x514
def rule := Lift.literal 199 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 127, 130, 132, 133, 139, 140, 141, 142, 145, 146, 148, 149, 153, 154, 155, 159, 163, 164, 165, 166, 170, 171, 173, 174, 176, 180, 181, 183, 184, 186, 190, 191, 195, 198]
def split : Second.Split 11 := ⟨4,2,10,4,7,1,rfl,rfl,rfl⟩
def frame : Frame := ⟨(22,-10),.east⟩
def schedule := 0xc00000100200000100200300000000100200300000100000000100000000100200300000100000000100000000100200300000000000000100200300000100200300000000000100200300000000100000000100200000000000000100200300400500000000100000100200000100200300400500600700800900000100200300400500600700800900a00b00000100200300400000000000000100200300000000000100200300000000100200300000000100200300000000000100200300400500600700800900a00b00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b00c00000100200300400500600700800900a00b

theorem valid : Carrier.Law rule 200 schedule :=
  Lift.checked (k:=199) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 127, 130, 132, 133, 139, 140, 141, 142, 145, 146, 148, 149, 153, 154, 155, 159, 163, 164, 165, 166, 170, 171, 173, 174, 176, 180, 181, 183, 184, 186, 190, 191, 195, 198]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 11 rule :=
  Lift.compatible (k:=199) (rs:=[11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 127, 130, 132, 133, 139, 140, 141, 142, 145, 146, 148, 149, 153, 154, 155, 159, 163, 164, 165, 166, 170, 171, 173, 174, 176, 180, 181, 183, 184, 186, 190, 191, 195, 198]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 200 schedule 6347 (start 12) gridRef13x514 := runRef13x514

theorem grid : Lift.gate 200 22 12 frame split 46896
    (Carrier.stop 200 schedule gridRef13x514) = true := by decide +kernel

theorem entered : Lift.Entry rule 46896 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-8,-20,32,39⟩ 199 12 46896
    (Carrier.stop 200 schedule gridRef13x514) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 46896 ≤ 199 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 46896 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 198 [11, 24, 37, 50, 63, 75, 76, 77, 81, 82, 86, 87, 91, 92, 93, 97, 98, 99, 100, 105, 117, 127, 130, 132, 133, 139, 140, 141, 142, 145, 146, 148, 149, 153, 154, 155, 159, 163, 164, 165, 166, 170, 171, 173, 174, 176, 180, 181, 183, 184, 186, 190, 191, 195, 198]

theorem transferred : RawEntry witness split 46896 frame ∧ Lift.Compatible 11 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 46896 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 46896 (Lift.period 11) = turns split :=
  Lift.order (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=46896) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (46896+i)) 972 (2,-2) :=
  Lift.carried (m:=11) (d:=split) (F:=frame) (w:=witness) (T:=46896) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 199 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 46896 frame ∧
      Highway (fun i => orbit v (46896+i)) (Lift.period 11) (twice frame.unit) :=
  Completion.every (B:=199) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref13x514
