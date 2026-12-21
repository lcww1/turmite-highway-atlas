import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLLRRLRLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-477,-1026,9,9⟩,0x1c0e0fcfe7fffffdfe7f,⟨[.left,.left,.right,.left,.right,.right,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 2045086181
def period : Nat := 152

def a0 : Packed := ⟨(-473,-1018),.west,0x1000000000000000004020000000000000a060200000000000c090502000000000006070704010000030403040704010000000001010202000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-471,-1024),.west,0x2020200000000000005050200000000000a060301000000000c090503010000000006080805020000040706060805020000010506040405020000000202020202020000000000000000000000⟩
def a128 : Packed := ⟨(-477,-1024),.west,0x2020200000000000005050200000000000b070301000000000d0a0605040200000007090908060200040707080b07030100010508070606040200000203040303060300000000000101020200⟩
def a152 : Packed := ⟨(-475,-1020),.west,0x2020200000000000005050200000000000b070401000000000d0a0706040200000007090b0a060200040707080c09050200010508070607070401000203040304070401000000000101020200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a152 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a152 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a152 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLLRRLRLLRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLLRRLRLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLLRRLRLLRR.blank_if_entry
