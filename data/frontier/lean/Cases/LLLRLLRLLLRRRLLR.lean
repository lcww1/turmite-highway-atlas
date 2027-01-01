import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLLLRRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-234,-2686,10,10⟩,0xf03e0f83e0ffbfefffffffbfc,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 41369168217
def period : Nat := 324

def a0 : Packed := ⟨(-233,-2682),.east,0x4070000000000000000030607000000000000000306070000000000000003060700000000000000030607090d020f000000030607070a0b0a0000000307040406060807000003030101030302020000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-227,-2680),.west,0x4070000000000000000030607000000000000000306070000000000000103060700000000000001040607090d020f000001040607070b0c0b0000010407060607090b08000307040406060605030003030101030301010000000000000000000000⟩
def a128 : Packed := ⟨(-231,-2684),.east,0x50800000000000000010407080000000000000104070800000000000001040708000000000000010407090b1005100000010407090d120f0c0000010407070a0b0b0c08000307040406060907030003030101030302020000000000000000000000⟩
def a192 : Packed := ⟨(-225,-2684),.east,0x50800000000000000010407080000000000000104070800000000000001040708000000000000010407090b1005100000010407090d120f0c0002030407070b0c0b0c08020607060607090b08030307040406060605030003030101030301010000⟩
def a256 : Packed := ⟨(-227,-2678),.west,0x303050800000000000003070607080000000000030606070800000000000306060708000000000003060607090b1005100003060607090d120f0c0003060607070b0c0b0c08030607060607090b08030307040406060605030003030101030301010000⟩
def a320 : Packed := ⟨(-231,-2686),.east,0x304070900000000000004090908080000000000040707080800000000000306070808000000000003060708090b10051000030607090b1015100c00030607090d120f0c0c08030607070a0b0a0b08030307040406060706030003030101030301020000⟩
def a324 : Packed := ⟨(-231,-2684),.east,0x304070900000000000004090908080000000000040707080800000000000306070808000000000003060708090b10051000030607090b1015100c00030607090d120f0c0c08030607070a0b0a0c08030307040406060807030003030101030302020000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a324 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a324 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a324 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLLLRRRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLRRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLRRRLLR.blank_if_entry
