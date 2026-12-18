import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runOrder224 169 0xa00b00c00d00e00000100200000100000100200300400000000000000100000000000000100200000100200000100200300400000100000000000000100000100000100000100000000100200300000100200300400500600000100200300400500000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009 25 "" 16384 4923
#last_grid gridOrder224 runOrder224

namespace Order224
def rule := Lift.literal 168 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 116, 120, 121, 123, 125, 127, 129, 130, 131, 132, 134, 139, 142, 145, 146, 147, 148, 150, 151, 152, 153, 158, 160, 163]
def split : Second.Split 9 := ⟨2,6,4,4,1,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-4,-15),.south⟩
def schedule := 0xa00b00c00d00e00000100200000100000100200300400000000000000100000000000000100200000100200000100200300400000100000000000000100000100000100000100000000100200300000100200300400500600000100200300400500000100200300400500600700800900a00b00c00000000100000000000000100200000100200300000100000000000100200300400500000100000000000100200300400500600700800900000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a00000100200300400500600700800900a000001002003004005006007008009

theorem valid : Carrier.Law rule 169 schedule :=
  Lift.checked (k:=168) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 116, 120, 121, 123, 125, 127, 129, 130, 131, 132, 134, 139, 142, 145, 146, 147, 148, 150, 151, 152, 153, 158, 160, 163]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 9 rule :=
  Lift.compatible (k:=168) (rs:=[9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 116, 120, 121, 123, 125, 127, 129, 130, 131, 132, 134, 139, 142, 145, 146, 147, 148, 150, 151, 152, 153, 158, 160, 163]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 169 schedule 4923 (start 25) gridOrder224 := runOrder224

theorem grid : Lift.gate 169 13 25 frame split 38295
    (Carrier.stop 169 schedule gridOrder224) = true := by decide +kernel

theorem entered : Lift.Entry rule 38295 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-21,-16,37,34⟩ 168 25 38295
    (Carrier.stop 169 schedule gridOrder224) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 38295 ≤ 168 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 38295 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 163 [9, 20, 31, 42, 53, 63, 64, 65, 67, 73, 74, 75, 77, 81, 84, 85, 86, 87, 89, 90, 103, 109, 116, 120, 121, 123, 125, 127, 129, 130, 131, 132, 134, 139, 142, 145, 146, 147, 148, 150, 151, 152, 153, 158, 160, 163]

theorem transferred : RawEntry witness split 38295 frame ∧ Lift.Compatible 9 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 38295 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 38295 (Lift.period 9) = turns split :=
  Lift.order (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=38295) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (38295+i)) 812 (-2,-2) :=
  Lift.carried (m:=9) (d:=split) (F:=frame) (w:=witness) (T:=38295) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 168 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 38295 frame ∧
      Highway (fun i => orbit v (38295+i)) (Lift.period 9) (twice frame.unit) :=
  Completion.every (B:=168) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Order224
