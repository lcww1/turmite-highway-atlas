import TurmiteLean.Completion
import TurmiteLean.CarrierJoin

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight
open TurmiteLean.Highways.SingleRight.Second.Atlas
open KernelMachine

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#carrier_part runSmall163x68361 163 0x1002003000001002003000000000001000000000001000001002000000000000001002000001000001002000001002000000000001002000000001002003000000000001002000001002003004005006000001002003004005006007008009000001002003004005006007008000000001000000001002000001000000001000000001002003004000000000001000001002000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008 34 "" 16384 10830
#last_grid gridSmall163x68361 runSmall163x68361

namespace Small163x68361
def rule := Lift.literal 162 [8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 65, 67, 68, 69, 74, 75, 77, 78, 80, 83, 84, 86, 87, 96, 106, 113, 116, 117, 118, 122, 123, 126, 127, 128, 131, 134, 136, 139, 140, 141, 142, 145, 147, 148, 149, 151, 152, 153, 157, 161, 162]
def split : Second.Split 8 := ⟨4,3,3,1,3,5,rfl,rfl,rfl⟩
def frame : Frame := ⟨(11,-27),.east⟩
def schedule := 0x1002003000001002003000000000001000000000001000001002000000000000001002000001000001002000001002000000000001002000000001002003000000000001002000001002003004005006000001002003004005006007008009000001002003004005006007008000000001000000001002000001000000001000000001002003004000000000001000001002000001000000000000001002003004005006007008000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008009000001002003004005006007008

theorem valid : Carrier.Law rule 163 schedule :=
  Lift.checked (k:=162) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 65, 67, 68, 69, 74, 75, 77, 78, 80, 83, 84, 86, 87, 96, 106, 113, 116, 117, 118, 122, 123, 126, 127, 128, 131, 134, 136, 139, 140, 141, 142, 145, 147, 148, 149, 151, 152, 153, 157, 161, 162]) (by decide +kernel)

theorem prefix_agrees : Lift.Compatible 8 rule :=
  Lift.compatible (k:=162) (rs:=[8, 18, 28, 38, 48, 57, 58, 59, 60, 62, 65, 67, 68, 69, 74, 75, 77, 78, 80, 83, 84, 86, 87, 96, 106, 113, 116, 117, 118, 122, 123, 126, 127, 128, 131, 134, 136, 139, 140, 141, 142, 145, 147, 148, 149, 151, 152, 153, 157, 161, 162]) (by decide +kernel)

theorem blank_chain : Carrier.Chain 163 schedule 10830 (start 34) gridSmall163x68361 := runSmall163x68361

theorem grid : Lift.gate 163 15 34 frame split 68898
    (Carrier.stop 163 schedule gridSmall163x68361) = true := by decide +kernel

theorem entered : Lift.Entry rule 68898 frame split :=
  Lift.gate_entry valid blank_chain grid

theorem traversal : Lift.actions rule 68898 (Lift.period 8) = turns split :=
  Lift.order (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=68898) entered prefix_agrees

theorem least : Highway (fun i => orbit rule (68898+i)) 732 (2,-2) :=
  Lift.carried (m:=8) (d:=split) (F:=frame) (w:=rule) (T:=68898) entered prefix_agrees

theorem primitive : Reachability.Primitive rule :=
  Completion.checked (by decide +kernel)

theorem aligned : Reachability.AlignedWalk rule split 68898 frame :=
  Reachability.realised entered prefix_agrees

#print axioms primitive
#print axioms aligned
#print axioms entered
#print axioms traversal
#print axioms least
end Small163x68361
