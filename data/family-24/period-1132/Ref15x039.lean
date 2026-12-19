import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x039 215 0xe00000000000000000100200000000100200000100200300400000000000100200000100200000000000100000100000100200000100000000000100200300400500600700000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 18 "" 16384 8572
#last_grid gridRef15x039 runRef15x039

namespace Ref15x039
def rule := Lift.literal 214 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 187, 188, 189, 192, 195, 196, 197, 202, 205, 206, 209, 210, 211, 212, 213]
def split : Second.Split 13 := ⟨0,2,11,10,9,2,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-11,-12),.south⟩
def schedule := 0xe00000000000000000100200000000100200000100200300400000000000100200000100200000000000100000100000100200000100000000000100200300400500600700000100200000000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 215 schedule :=
  Lift.checked (k:=214) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 187, 188, 189, 192, 195, 196, 197, 202, 205, 206, 209, 210, 211, 212, 213]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=214) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 187, 188, 189, 192, 195, 196, 197, 202, 205, 206, 209, 210, 211, 212, 213]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 215 schedule 8572 (start 18) gridRef15x039 := runRef15x039

theorem grid : Lift.gate 215 19 18 frame split 69197
    (Carrier.stop 215 schedule gridRef15x039) = true := by decide +kernel

theorem entered : Lift.Entry rule 69197 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-14,-19,35,45⟩ 214 18 69197
    (Carrier.stop 215 schedule gridRef15x039) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 69197 ≤ 214 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 69197 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 213 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 165, 168, 176, 177, 178, 180, 183, 185, 187, 188, 189, 192, 195, 196, 197, 202, 205, 206, 209, 210, 211, 212, 213]

theorem transferred : RawEntry witness split 69197 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 69197 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 69197 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=69197) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (69197+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=69197) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 214 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 69197 frame ∧
      Highway (fun i => orbit v (69197+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=214) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x039
