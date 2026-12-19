import CheckPrefix

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runRef15x786 242 0xe00000100200300000100200300400000100200300000100200000100000100200000000000100000000000000000100000100200000100000000100000100000100200000000000100000100200300400500000100200000000100200000000000000000000000000000100200300400000100000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d 17 "" 16384 11021
#last_grid gridRef15x786 runRef15x786

namespace Ref15x786
def rule := Lift.literal 241 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 186, 192, 194, 195, 196, 199, 201, 203, 204, 206, 209, 211, 212, 213, 214, 215, 217, 218, 219, 222, 224, 227, 231, 236, 240]
def split : Second.Split 13 := ⟨4,8,2,6,3,11,rfl,rfl,rfl⟩
def frame : Frame := ⟨(-10,-11),.south⟩
def schedule := 0xe00000100200300000100200300400000100200300000100200000100000100200000000000100000000000000000100000100200000100000000100000100000100200000000000100000100200300400500000100200000000100200000000000000000000000000000100200300400000100000100200000000000100000000000100000000000100200300000000100200000100000100000100200300400500000100200300400000000100000100200300400000100000000100200300400500600000100000000100000100200000000100000100000000000100000100200300000000000100200300400500600700800900a00b00c00d00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d00e00000100200300400500600700800900a00b00c00d

theorem valid : Carrier.Law rule 242 schedule :=
  Lift.checked (k:=241) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 186, 192, 194, 195, 196, 199, 201, 203, 204, 206, 209, 211, 212, 213, 214, 215, 217, 218, 219, 222, 224, 227, 231, 236, 240]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 13 rule :=
  Lift.compatible (k:=241) (rs:=[13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 186, 192, 194, 195, 196, 199, 201, 203, 204, 206, 209, 211, 212, 213, 214, 215, 217, 218, 219, 222, 224, 227, 231, 236, 240]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 242 schedule 11021 (start 17) gridRef15x786 := runRef15x786

theorem grid : Lift.gate 242 19 17 frame split 76975
    (Carrier.stop 242 schedule gridRef15x786) = true := by decide +kernel

theorem entered : Lift.Entry rule 76975 frame split :=
  Lift.gate_entry valid blank_chain grid

open Reachability Balance

theorem mass : Balance.test ⟨-13,-18,35,42⟩ 241 17 76975
    (Carrier.stop 242 schedule gridRef15x786) = true := by decide +kernel

theorem bounded (p : Cell) : FreeTurn.count rule p 76975 ≤ 241 :=
  Balance.measured valid blank_chain mass p

theorem origin : RawEntry rule split 76975 frame :=
  Balance.raw entered bounded (by decide) (by rw [rule,Lift.length];decide)

def witness := Lift.literal 240 [13, 28, 43, 58, 73, 87, 88, 89, 93, 95, 96, 97, 99, 101, 102, 105, 107, 108, 110, 117, 118, 120, 125, 127, 128, 133, 139, 141, 143, 146, 147, 151, 152, 153, 155, 156, 157, 159, 160, 161, 164, 166, 171, 172, 173, 174, 175, 176, 177, 178, 179, 182, 183, 186, 192, 194, 195, 196, 199, 201, 203, 204, 206, 209, 211, 212, 213, 214, 215, 217, 218, 219, 222, 224, 227, 231, 236, 240]

theorem transferred : RawEntry witness split 76975 frame ∧ Lift.Compatible 13 witness :=
  Reachability.extend origin prefix_agrees (by decide) (Balance.covered bounded)
    (CheckPrefix.sound (by decide +kernel))

theorem primitive : Primitive witness := Completion.checked (by decide +kernel)

theorem aligned : AlignedWalk witness split 76975 frame :=
  Reachability.realised transferred.1.lift transferred.2

theorem traversal : Lift.actions witness 76975 (Lift.period 13) = turns split :=
  Lift.order (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=76975) transferred.1.lift transferred.2

theorem least : Highway (fun i => orbit witness (76975+i)) 1132 (-2,-2) :=
  Lift.carried (m:=13) (d:=split) (F:=frame) (w:=witness) (T:=76975) transferred.1.lift transferred.2

theorem every (M : Nat) (h : 241 ≤ M) :
    ∃ v : Word, v.turns.length = M ∧ Primitive v ∧
      AlignedWalk v split 76975 frame ∧
      Highway (fun i => orbit v (76975+i)) (Lift.period 13) (twice frame.unit) :=
  Completion.every (B:=241) entered prefix_agrees bounded (by decide)
    (by rw [rule,Lift.length];decide) (by decide) (by decide +kernel) M h

#print axioms transferred
#print axioms primitive
#print axioms traversal
#print axioms least
#print axioms every
end Ref15x786
