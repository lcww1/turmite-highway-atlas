import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x318 195 0xe00000100000000100000100000100200300400500000100200300400500600000000000000100200000000000000100000100200000000000100200300000000100200000000000100000000000000000100200000000000000000000100000100000000000000100200000100200300000100000100200000000000000100200300000000000000100200000000100200300000000100200000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 29 "" 16384 6201
#last_grid gridRef15x318 runRef15x318

namespace Ref15x318
def rule := Lift.literal 194 [13, 28, 43, 58, 73, 88, 89, 90, 92, 95, 96, 100, 101, 104, 105, 106, 107, 111, 112, 113, 114, 117, 119, 123, 126, 127, 128, 129, 131, 133, 134, 135, 136, 137, 138, 141, 142, 143, 144, 145, 147, 148, 149, 152, 153, 157, 158, 159, 162, 164, 165, 166, 167, 170, 171, 172, 173, 180, 186, 188, 190, 191, 193]
def split : Second.Split 13 := ⟨1,10,10,9,1,3,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-22,-11),.south⟩
def schedule := 0xe00000100000000100000100000100200300400500000100200300400500600000000000000100200000000000000100000100200000000000100200300000000100200000000000100000000000000000100200000000000000000000100000100000000000000100200000100200300000100000100200000000000000100200300000000000000100200000000100200300000000100200000100000000000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 195 schedule :=
  Lift.checked (k:=194) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 92, 95, 96, 100, 101, 104, 105, 106, 107, 111, 112, 113, 114, 117, 119, 123, 126, 127, 128, 129, 131, 133, 134, 135, 136, 137, 138, 141, 142, 143, 144, 145, 147, 148, 149, 152, 153, 157, 158, 159, 162, 164, 165, 166, 167, 170, 171, 172, 173, 180, 186, 188, 190, 191, 193]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=194) (rs:=[13, 28, 43, 58, 73, 88, 89, 90, 92, 95, 96, 100, 101, 104, 105, 106, 107, 111, 112, 113, 114, 117, 119, 123, 126, 127, 128, 129, 131, 133, 134, 135, 136, 137, 138, 141, 142, 143, 144, 145, 147, 148, 149, 152, 153, 157, 158, 159, 162, 164, 165, 166, 167, 170, 171, 172, 173, 180, 186, 188, 190, 191, 193]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 195 schedule 6201 (start 29) gridRef15x318 := runRef15x318

theorem grid : Lift.gate 195 21 29 frame split 57835
    (Carrier.stop 195 schedule gridRef15x318) = true := by decide +kernel

theorem entered : Lift.Entry rule 57835 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-25,-20,44,42⟩ 194 29 57835
    (Carrier.stop 195 schedule gridRef15x318) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 57835 ≤ 194 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 57835 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 193 [13, 28, 43, 58, 73, 88, 89, 90, 92, 95, 96, 100, 101, 104, 105, 106, 107, 111, 112, 113, 114, 117, 119, 123, 126, 127, 128, 129, 131, 133, 134, 135, 136, 137, 138, 141, 142, 143, 144, 145, 147, 148, 149, 152, 153, 157, 158, 159, 162, 164, 165, 166, 167, 170, 171, 172, 173, 180, 186, 188, 190, 191, 193]

theorem transferred : RawEntry witness split 57835 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 57835 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 57835 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57835) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (57835+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=57835) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 194 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 57835 frame ∧
      Highway (fun i => orbit v (57835+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=194) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x318
