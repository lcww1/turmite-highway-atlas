import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRRLRLRRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨577,227,10,10⟩,0x381f0fc7e3f1f8fe3f0f83c0,⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.right,.right,.left,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 817574413
def period : Nat := 252

def a0 : Packed := ⟨(579,232),.east,0x30a09000000000000030805030c0000000003070401090c0000000306000e080b00000003060c07050a00000000030c030f090000000000030c0d0703000000000003030303000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(583,230),.east,0x40c0a000000000000040c0a060d00000000030a09060d0d000000030804120c0d00000003070e09070c00000000030d040f090000000000030c0e0703000000000003030303000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(581,230),.west,0x40c0a000000000000040c0a060d00000000030a09060d0d000000030804120c0d00000003070e09070c00000003060d040f0900000000030c130f070300000000030c0d0703000000000003030303000000000000000000000000000000⟩
def a192 : Packed := ⟨(585,228),.east,0x40c0a000000000000040c0a060d00000000030a09060d0d000000030805130c0d00000003071310090c0000000306100d160a00000000030c171308030000000006100e0703000000000006080403000000000000000101000000000000⟩
def a252 : Packed := ⟨(581,230),.east,0x40c0a000000000000040c0a060d00000000030a09060d0d000000030805130c0d00000003071411090c0000000306100e180b00000003060c17150a04000000030c130f090400000000030c0d0703000000000003030303000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a252 60 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a252 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a252 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRRLRLRRLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRRLRLRRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRRLRLRRLLL.blank_if_entry
