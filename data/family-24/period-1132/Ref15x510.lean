import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x510 237 0xe00000000100000100000100200000000100200000100200300000000000000100000100000000100000000000100000000000000000000100200300000000000100200300000100000100200000000000000000100200000100200300000000000100000000100000100000100000100200300000000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 33 "" 16384 14151
#last_grid gridRef15x510 runRef15x510

namespace Ref15x510
def rule := Lift.literal 236 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 183, 184, 185, 188, 190, 194, 195, 196, 200, 201, 202, 203, 204, 205, 207, 208, 209, 211, 212, 214, 216, 217, 218, 219, 223, 226, 227, 230, 232, 234, 235]
def split : Second.Split 13 := ⟨3,0,6,7,11,7,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-15),.south⟩
def schedule := 0xe00000000100000100000100200000000100200000100200300000000000000100000100000000100000000000100000000000000000000100200300000000000100200300000100000100200000000000000000100200000100200300000000000100000000100000100000100000100200300000000000000000000000100000100200300400500600700000100000000100200300400500600000000000000100200300400000100000000000000100200000100200300400500000000000000000000100000000100200000000100000100000100200000000100200000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 237 schedule :=
  Lift.checked (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 183, 184, 185, 188, 190, 194, 195, 196, 200, 201, 202, 203, 204, 205, 207, 208, 209, 211, 212, 214, 216, 217, 218, 219, 223, 226, 227, 230, 232, 234, 235]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=236) (rs:=[13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 183, 184, 185, 188, 190, 194, 195, 196, 200, 201, 202, 203, 204, 205, 207, 208, 209, 211, 212, 214, 216, 217, 218, 219, 223, 226, 227, 230, 232, 234, 235]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 237 schedule 14151 (start 33) gridRef15x510 := runRef15x510

theorem grid : Lift.gate 237 13 33 frame split 101075
    (Carrier.stop 237 schedule gridRef15x510) = true := by decide +kernel

theorem entered : Lift.Entry rule 101075 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-29,-16,50,43⟩ 236 33 101075
    (Carrier.stop 237 schedule gridRef15x510) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 101075 ≤ 236 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 101075 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 235 [13, 28, 43, 58, 73, 87, 88, 91, 92, 95, 97, 99, 100, 103, 104, 106, 107, 108, 109, 110, 111, 117, 120, 121, 122, 123, 125, 130, 131, 132, 133, 140, 141, 143, 151, 153, 154, 155, 156, 157, 158, 159, 163, 165, 167, 169, 170, 172, 173, 174, 178, 181, 182, 183, 184, 185, 188, 190, 194, 195, 196, 200, 201, 202, 203, 204, 205, 207, 208, 209, 211, 212, 214, 216, 217, 218, 219, 223, 226, 227, 230, 232, 234, 235]

theorem transferred : RawEntry witness split 101075 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 101075 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 101075 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=101075) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (101075+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=101075) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 236 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 101075 frame ∧
      Highway (fun i => orbit v (101075+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=236) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x510
