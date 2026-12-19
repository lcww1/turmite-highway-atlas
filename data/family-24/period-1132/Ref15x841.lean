import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x841 221 0xe00000100000000000100000100000100000100000100200300400500600000000000100200000100000100000100000000000000000000000000100000000100200000100000100200000100000000100000000100000000100000100000000100000100000000100200300000000100000100200000000000000100200000100200300000000000100000000100200000000000000100000000100200000000100000000000100000000100000000100000100000000000100200000000000000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 12447
#last_grid gridRef15x841 runRef15x841

namespace Ref15x841
def rule := Lift.literal 220 [13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 180, 182, 183, 184, 185, 186, 187, 188, 189, 191, 193, 195, 198, 199, 200, 207, 209, 211, 213, 215, 216, 217, 219]
def split : Second.Split 13 := ⟨5,0,1,5,11,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(14,-22),.east⟩
def schedule := 0xe00000100000000000100000100000100000100000100200300400500600000000000100200000100000100000100000000000000000000000000100000000100200000100000100200000100000000100000000100000000100000100000000100000100000000100200300000000100000100200000000000000100200000100200300000000000100000000100200000000000000100000000100200000000100000000000100000000100000000100000100000000000100200000000000000100200300000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 221 schedule :=
  Lift.checked (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 180, 182, 183, 184, 185, 186, 187, 188, 189, 191, 193, 195, 198, 199, 200, 207, 209, 211, 213, 215, 216, 217, 219]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=220) (rs:=[13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 180, 182, 183, 184, 185, 186, 187, 188, 189, 191, 193, 195, 198, 199, 200, 207, 209, 211, 213, 215, 216, 217, 219]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 221 schedule 12447 (start 17) gridRef15x841 := runRef15x841

theorem grid : Lift.gate 221 15 17 frame split 80420
    (Carrier.stop 221 schedule gridRef15x841) = true := by decide +kernel

theorem entered : Lift.Entry rule 80420 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-25,42,47⟩ 220 17 80420
    (Carrier.stop 221 schedule gridRef15x841) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 80420 ≤ 220 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 80420 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 219 [13, 28, 43, 58, 73, 87, 88, 92, 93, 94, 95, 98, 99, 100, 102, 104, 105, 107, 108, 110, 111, 112, 114, 115, 118, 119, 121, 122, 123, 124, 127, 128, 130, 131, 132, 136, 139, 140, 141, 142, 145, 147, 148, 152, 153, 155, 157, 158, 160, 162, 163, 165, 166, 168, 169, 171, 174, 176, 179, 180, 182, 183, 184, 185, 186, 187, 188, 189, 191, 193, 195, 198, 199, 200, 207, 209, 211, 213, 215, 216, 217, 219]

theorem transferred : RawEntry witness split 80420 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 80420 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 80420 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=80420) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (80420+i)) 1132 (2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=80420) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 220 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 80420 frame ∧
      Highway (fun i => orbit v (80420+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=220) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x841
