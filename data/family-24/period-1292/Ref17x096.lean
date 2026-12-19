import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef17x096 223 0x1001100000100000000000100200300400500600000000000000000100000100200000100200300400000000100000000000100200300000100200000100200300400000100200000000000000000000100000100000000000000000000000000100200000100200000000000100200300000100000100200300400000000100200300000000100000000000000100000000000100200000100200000100000000100200300000000100200000100200000100200300000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f 25 "" 16384 8201
#last_grid gridRef17x096 runRef17x096

namespace Ref17x096
def rule := Lift.literal 222 [15, 32, 49, 66, 83, 101, 105, 108, 111, 112, 116, 117, 119, 122, 125, 126, 127, 129, 130, 131, 132, 134, 135, 139, 140, 145, 147, 151, 152, 153, 156, 159, 160, 161, 162, 163, 164, 165, 166, 168, 170, 171, 172, 173, 174, 175, 178, 183, 186, 190, 191, 192, 194, 195, 200, 203, 205, 206, 207, 208, 209, 216, 217, 218, 220]
def split : Second.Split 15 := ⟨12,7,15,0,6,0,rfl,rfl,rfl⟩
def frame : Frame := ⟨(17,22),.north⟩
def schedule := 0x1001100000100000000000100200300400500600000000000000000100000100200000100200300400000000100000000000100200300000100200000100200300400000100200000000000000000000100000100000000000000000000000000100200000100200000000000100200300000100000100200300400000000100200300000000100000000000000100000000000100200000100200000100000000100200300000000100200000100200000100200300000100200300400500600700800900a00b00c00d00e00f01001100000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f01000000100200300400500600700800900a00b00c00d00e00f

theorem valid : Carrier.Law rule 223 schedule :=
  Lift.checked (k:=222) (rs:=[15, 32, 49, 66, 83, 101, 105, 108, 111, 112, 116, 117, 119, 122, 125, 126, 127, 129, 130, 131, 132, 134, 135, 139, 140, 145, 147, 151, 152, 153, 156, 159, 160, 161, 162, 163, 164, 165, 166, 168, 170, 171, 172, 173, 174, 175, 178, 183, 186, 190, 191, 192, 194, 195, 200, 203, 205, 206, 207, 208, 209, 216, 217, 218, 220]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 15 rule :=
  Lift.compatible (k:=222) (rs:=[15, 32, 49, 66, 83, 101, 105, 108, 111, 112, 116, 117, 119, 122, 125, 126, 127, 129, 130, 131, 132, 134, 135, 139, 140, 145, 147, 151, 152, 153, 156, 159, 160, 161, 162, 163, 164, 165, 166, 168, 170, 171, 172, 173, 174, 175, 178, 183, 186, 190, 191, 192, 194, 195, 200, 203, 205, 206, 207, 208, 209, 216, 217, 218, 220]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 223 schedule 8201 (start 25) gridRef17x096 := runRef17x096

theorem grid : Lift.gate 223 22 25 frame split 96241
    (Carrier.stop 223 schedule gridRef17x096) = true := by decide +kernel

theorem entered : Lift.Entry rule 96241 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-15,43,48⟩ 222 25 96241
    (Carrier.stop 223 schedule gridRef17x096) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 96241 ≤ 222 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 96241 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 220 [15, 32, 49, 66, 83, 101, 105, 108, 111, 112, 116, 117, 119, 122, 125, 126, 127, 129, 130, 131, 132, 134, 135, 139, 140, 145, 147, 151, 152, 153, 156, 159, 160, 161, 162, 163, 164, 165, 166, 168, 170, 171, 172, 173, 174, 175, 178, 183, 186, 190, 191, 192, 194, 195, 200, 203, 205, 206, 207, 208, 209, 216, 217, 218, 220]

theorem transferred : RawEntry witness split 96241 frame ∧ Lift.Compatible 15 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 96241 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 96241 (Lift.period 15) = turns split :=
  Lift.order (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=96241) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (96241+i)) 1292 (2,2) :=
  Lift.carried (m:=15) (d:=split) (F:=frame) (w:=witness) (T:=96241) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 222 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 96241 frame ∧
      Highway (fun i => orbit v (96241+i)) (Lift.period 15) (twice frame.unit) :=
  Completion.every (B:=222) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref17x096
