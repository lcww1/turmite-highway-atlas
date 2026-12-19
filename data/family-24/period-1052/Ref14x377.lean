import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x377 210 0xd00000000100200000000100000100200300400000000000100000000000000000000100000100200000000000100200300000000100000000000000100200000000100000100000100000000100200300000100200300400000000100000100200000100000000100000100200000000000100200000100200300000000100000100000100000100200300400500600000000000100200000100000000100000000000100200000100200300400000000100200300000000100200000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 20 "" 16384 8254
#last_grid gridRef14x377 runRef14x377

namespace Ref14x377
def rule := Lift.literal 209 [12, 26, 40, 54, 68, 82, 83, 84, 87, 88, 92, 93, 98, 101, 102, 103, 105, 106, 108, 111, 112, 113, 120, 122, 124, 126, 127, 131, 134, 135, 136, 139, 141, 142, 144, 147, 149, 150, 155, 159, 160, 162, 164, 166, 167, 170, 171, 172, 173, 175, 176, 180, 181, 182, 185, 187, 188, 189, 190, 191, 192, 194, 195, 196, 201, 203, 204, 207, 208]
def split : Second.Split 12 := ⟨7,3,12,2,7,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,-15),.east⟩
def schedule := 0xd00000000100200000000100000100200300400000000000100000000000000000000100000100200000000000100200300000000100000000000000100200000000100000100000100000000100200300000100200300400000000100000100200000100000000100000100200000000000100200000100200300000000100000100000100000100200300400500600000000000100200000100000000100000000000100200000100200300400000000100200300000000100200000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 210 schedule :=
  Lift.checked (k:=209) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 87, 88, 92, 93, 98, 101, 102, 103, 105, 106, 108, 111, 112, 113, 120, 122, 124, 126, 127, 131, 134, 135, 136, 139, 141, 142, 144, 147, 149, 150, 155, 159, 160, 162, 164, 166, 167, 170, 171, 172, 173, 175, 176, 180, 181, 182, 185, 187, 188, 189, 190, 191, 192, 194, 195, 196, 201, 203, 204, 207, 208]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=209) (rs:=[12, 26, 40, 54, 68, 82, 83, 84, 87, 88, 92, 93, 98, 101, 102, 103, 105, 106, 108, 111, 112, 113, 120, 122, 124, 126, 127, 131, 134, 135, 136, 139, 141, 142, 144, 147, 149, 150, 155, 159, 160, 162, 164, 166, 167, 170, 171, 172, 173, 175, 176, 180, 181, 182, 185, 187, 188, 189, 190, 191, 192, 194, 195, 196, 201, 203, 204, 207, 208]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 210 schedule 8254 (start 20) gridRef14x377 := runRef14x377

theorem grid : Lift.gate 210 15 20 frame split 60718
    (Carrier.stop 210 schedule gridRef14x377) = true := by decide +kernel

theorem entered : Lift.Entry rule 60718 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-16,-18,35,42⟩ 209 20 60718
    (Carrier.stop 210 schedule gridRef14x377) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 60718 ≤ 209 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 60718 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 208 [12, 26, 40, 54, 68, 82, 83, 84, 87, 88, 92, 93, 98, 101, 102, 103, 105, 106, 108, 111, 112, 113, 120, 122, 124, 126, 127, 131, 134, 135, 136, 139, 141, 142, 144, 147, 149, 150, 155, 159, 160, 162, 164, 166, 167, 170, 171, 172, 173, 175, 176, 180, 181, 182, 185, 187, 188, 189, 190, 191, 192, 194, 195, 196, 201, 203, 204, 207, 208]

theorem transferred : RawEntry witness split 60718 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 60718 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 60718 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=60718) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (60718+i)) 1052 (2,-2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=60718) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 209 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 60718 frame ∧
      Highway (fun i => orbit v (60718+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=209) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x377
