import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef14x153 241 0xd00000100200300400000000000100200000100200000100200000100200300400500000000100000100000100000000000000000000000100000000100200000100000000000000000000100200000100000100000000100200300400000000100200000100200300000100000100000000100200000000100000000000100000000000000100200300000000100200300400500600700000000100200000000000000000100200000000000100000000100200300000000100200000000000000000000000100000100200000100000000100000100200000100000100000100200300000000000100000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c 28 "" 16384 12239
#last_grid gridRef14x153 runRef14x153

namespace Ref14x153
def rule := Lift.literal 240 [12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 195, 196, 198, 201, 202, 204, 205, 206, 207, 208, 209, 210, 212, 214, 216, 217, 223, 226, 229, 232, 233, 234, 239]
def split : Second.Split 12 := ⟨8,10,2,1,0,10,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-7,19),.west⟩
def schedule := 0xd00000100200300400000000000100200000100200000100200000100200300400500000000100000100000100000000000000000000000100000000100200000100000000000000000000100200000100000100000000100200300400000000100200000100200300000100000100000000100200000000100000000000100000000000000100200300000000100200300400500600700000000100200000000000000000100200000000000100000000100200300000000100200000000000000000000000100000100200000100000000100000100200000100000100000100200300000000000100000100000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c

theorem valid : Carrier.Law rule 241 schedule :=
  Lift.checked (k:=240) (rs:=[12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 195, 196, 198, 201, 202, 204, 205, 206, 207, 208, 209, 210, 212, 214, 216, 217, 223, 226, 229, 232, 233, 234, 239]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 12 rule :=
  Lift.compatible (k:=240) (rs:=[12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 195, 196, 198, 201, 202, 204, 205, 206, 207, 208, 209, 210, 212, 214, 216, 217, 223, 226, 229, 232, 233, 234, 239]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 241 schedule 12239 (start 28) gridRef14x153 := runRef14x153

theorem grid : Lift.gate 241 15 28 frame split 83906
    (Carrier.stop 241 schedule gridRef14x153) = true := by decide +kernel

theorem entered : Lift.Entry rule 83906 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-24,-20,45,43⟩ 240 28 83906
    (Carrier.stop 241 schedule gridRef14x153) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 83906 ≤ 240 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 83906 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 239 [12, 26, 40, 54, 68, 82, 84, 86, 87, 88, 92, 94, 96, 99, 101, 102, 104, 107, 109, 110, 111, 112, 113, 114, 115, 118, 119, 123, 124, 126, 127, 128, 131, 132, 133, 134, 135, 138, 139, 147, 148, 152, 153, 154, 155, 157, 158, 159, 161, 162, 165, 166, 168, 170, 174, 177, 178, 183, 184, 186, 188, 191, 192, 193, 194, 195, 196, 198, 201, 202, 204, 205, 206, 207, 208, 209, 210, 212, 214, 216, 217, 223, 226, 229, 232, 233, 234, 239]

theorem transferred : RawEntry witness split 83906 frame ∧ Lift.Compatible 12 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 83906 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 83906 (Lift.period 12) = turns split :=
  Lift.order (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=83906) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (83906+i)) 1052 (-2,2) :=
  Lift.carried (m:=12) (d:=split) (F:=frame) (w:=witness) (T:=83906) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 240 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 83906 frame ∧
      Highway (fun i => orbit v (83906+i)) (Lift.period 12) (twice frame.unit) :=
  Completion.every (B:=240) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref14x153
