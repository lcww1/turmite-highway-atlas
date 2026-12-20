import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRRRRRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-145,-279,7,10⟩,0x1878f9f9fbf7efcf8f,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.right,.right,.right,.right,.right,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 136737182
def period : Nat := 268

def a0 : Packed := ⟨(-139,-271),.south,0x60200000000070c0702000000030b0c040100000b01040701000000070709010000000a0e0901000000040608030000000202030300000000000000000000000000000000⟩
def a64 : Packed := ⟨(-143,-275),.south,0x70300000000080d0803000000030b0c050200000b01040802000000070b0f030000000c15100401000006090b060100000203050501000000010101010000000000000000⟩
def a128 : Packed := ⟨(-141,-277),.south,0x70300000000080d0803000000030b0c050200000b01040904010000070c13070100000c16180d030000060b120d0300000204070803000000010103030000000000000000⟩
def a192 : Packed := ⟨(-143,-273),.north,0x70300000000080d0803000000040c0c050200000c03050904010000081017080201000c1a1d0f050100070c14100501000306090a05010000020305050100000001010101⟩
def a256 : Packed := ⟨(-143,-277),.south,0x70300000000080d0803000000040c0c050200000c04060b0702000009121a0c0401000c1b2013070100070c171608010003070a0d08010000030406080300000002020303⟩
def a268 : Packed := ⟨(-141,-273),.south,0x70300000000080d0803000000040c0d060200000c04070c0702000009131b0c0401000c1b2114070100070c171709010003070a0e09010000030406080300000002020303⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a268 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a268 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a268 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRLRRRRRRRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRRRRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRRRRRRLL.blank_if_entry
