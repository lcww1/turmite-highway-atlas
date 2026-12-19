import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef16x087 243 0xf00000000100000000000000000100000000100000000000100000000000100000000100200000100200300000100000100000100200000100000100200300400500600000100000000000100200000100000100000000000100200000100200300000000000100200000100000100200000000000100200000100200000100200300400000000000000100200300400000000000000000100200300400500000100200300000000100000100000000000000100200000000000100000000100200000100200000100200300000100000100000000100000000100000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e 17 "" 16384 15501
#last_grid gridRef16x087 runRef16x087

namespace Ref16x087
def rule := Lift.literal 242 [14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 101, 102, 104, 106, 110, 113, 116, 117, 119, 120, 121, 124, 125, 126, 127, 129, 131, 132, 136, 142, 143, 144, 145, 146, 151, 152, 153, 154, 159, 162, 165, 166, 167, 170, 172, 175, 176, 177, 181, 184, 185, 186, 188, 190, 193, 194, 195, 197, 204, 206, 209, 211, 213, 217, 220, 221, 223, 224, 225, 227, 228, 229, 231, 232, 234, 235, 236, 237, 238, 240, 241]
def split : Second.Split 14 := ⟨11,7,2,0,5,12,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xf00000000100000000000000000100000000100000000000100000000000100000000100200000100200300000100000100000100200000100000100200300400500600000100000000000100200000100000100000000000100200000100200300000000000100200000100000100200000000000100200000100200000100200300400000000000000100200300400000000000000000100200300400500000100200300000000100000100000000000000100200000000000100000000100200000100200000100200300000100000100000000100000000100000100000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e00f00000100200300400500600700800900a00b00c00d00e

theorem valid : Carrier.Law rule 243 schedule :=
  Lift.checked (k:=242) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 101, 102, 104, 106, 110, 113, 116, 117, 119, 120, 121, 124, 125, 126, 127, 129, 131, 132, 136, 142, 143, 144, 145, 146, 151, 152, 153, 154, 159, 162, 165, 166, 167, 170, 172, 175, 176, 177, 181, 184, 185, 186, 188, 190, 193, 194, 195, 197, 204, 206, 209, 211, 213, 217, 220, 221, 223, 224, 225, 227, 228, 229, 231, 232, 234, 235, 236, 237, 238, 240, 241]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 14 rule :=
  Lift.compatible (k:=242) (rs:=[14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 101, 102, 104, 106, 110, 113, 116, 117, 119, 120, 121, 124, 125, 126, 127, 129, 131, 132, 136, 142, 143, 144, 145, 146, 151, 152, 153, 154, 159, 162, 165, 166, 167, 170, 172, 175, 176, 177, 181, 184, 185, 186, 188, 190, 193, 194, 195, 197, 204, 206, 209, 211, 213, 217, 220, 221, 223, 224, 225, 227, 228, 229, 231, 232, 234, 235, 236, 237, 238, 240, 241]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 243 schedule 15501 (start 17) gridRef16x087 := runRef16x087

theorem grid : Lift.gate 243 21 17 frame split 114119
    (Carrier.stop 243 schedule gridRef16x087) = true := by decide +kernel

theorem entered : Lift.Entry rule 114119 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,49,47⟩ 242 17 114119
    (Carrier.stop 243 schedule gridRef16x087) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 114119 ≤ 242 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 114119 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 241 [14, 30, 46, 62, 78, 93, 94, 96, 98, 99, 101, 102, 104, 106, 110, 113, 116, 117, 119, 120, 121, 124, 125, 126, 127, 129, 131, 132, 136, 142, 143, 144, 145, 146, 151, 152, 153, 154, 159, 162, 165, 166, 167, 170, 172, 175, 176, 177, 181, 184, 185, 186, 188, 190, 193, 194, 195, 197, 204, 206, 209, 211, 213, 217, 220, 221, 223, 224, 225, 227, 228, 229, 231, 232, 234, 235, 236, 237, 238, 240, 241]

theorem transferred : RawEntry witness split 114119 frame ∧ Lift.Compatible 14 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 114119 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 114119 (Lift.period 14) = turns split :=
  Lift.order (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=114119) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (114119+i)) 1212 (-2,-2) :=
  Lift.carried (m:=14) (d:=split) (F:=frame) (w:=witness) (T:=114119) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 242 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 114119 frame ∧
      Highway (fun i => orbit v (114119+i)) (Lift.period 14) (twice frame.unit) :=
  Completion.every (B:=242) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref16x087
