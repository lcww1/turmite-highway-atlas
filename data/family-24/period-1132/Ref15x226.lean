import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x226 189 0xe00000100200300400000000000100200000000100200000100200000100000000000100200300000100200000100200000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 6577
#last_grid gridRef15x226 runRef15x226

namespace Ref15x226
def rule := Lift.literal 188 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 170, 173, 176, 177, 180, 181, 182, 187]
def split : Second.Split 13 := ⟨1,4,2,9,7,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00000100200300400000000000100200000000100200000100200000100000000000100200300000100200000100200000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 189 schedule :=
  Lift.checked (k:=188) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 170, 173, 176, 177, 180, 181, 182, 187]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=188) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 170, 173, 176, 177, 180, 181, 182, 187]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 189 schedule 6577 (start 17) gridRef15x226 := runRef15x226

theorem grid : Lift.gate 189 21 17 frame split 59931
    (Carrier.stop 189 schedule gridRef15x226) = true := by decide +kernel

theorem entered : Lift.Entry rule 59931 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-20,36,43⟩ 188 17 59931
    (Carrier.stop 189 schedule gridRef15x226) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 59931 ≤ 188 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 59931 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 187 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 159, 162, 166, 167, 168, 170, 173, 176, 177, 180, 181, 182, 187]

theorem transferred : RawEntry witness split 59931 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 59931 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 59931 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=59931) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (59931+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=59931) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 188 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 59931 frame ∧
      Highway (fun i => orbit v (59931+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=188) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x226
