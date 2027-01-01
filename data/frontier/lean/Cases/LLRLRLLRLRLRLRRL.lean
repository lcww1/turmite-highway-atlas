import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRLLRLRLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1807,-2483,12,9⟩,0x71b77effeffeffcffcffcff0ff0,⟨[.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.left,.right,.left,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 49172204702
def period : Nat := 208

def a0 : Packed := ⟨(1807,-2475),.south,0x40000000a0a000e0f000001030007080a0b0b080000000103060505080e0e0600000002050301070b080706000000020201030a0b04010000000000000205040302000000000000000202000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(1815,-2479),.north,0x40000000a0a000f10000001030007080a0b0c090000000103060606080e0f07000000020504050a0b080807000000020203060c0c05020000000000010507040405020000000000020606020002020000000000020202020000000000000000000000000000000000⟩
def a128 : Packed := ⟨(1813,-2481),.south,0x203050000000a0a000f10000307060007080a0b0c090000030505070606080e0f07000002040506070a0b080807000002050304080e0e06020000000202010609060606020000000000020707020002020000000000020202020000000000000000000000000000000000⟩
def a192 : Packed := ⟨(1813,-2477),.north,0x203050000000a0a000f10000307060007080a0b0c090000040605080807080e0f070001030607080a0b0b080807000103060505080e0e0602000002050301070b080706020000020201030a0b040102020000000002050403020000000000000002020000000000000000⟩
def a208 : Packed := ⟨(1809,-2477),.south,0x203050000000b0b000f100003070600080b0c0c0d090000040605080a0a090e0f070001030607080a0b0b080807000103060505080e0e0602000002050301070b080706020000020201030a0b040102020000000002050403020000000000000002020000000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a208 16 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a208 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a208 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRLLRLRLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRLLRLRLRLRRL.blank_if_entry
