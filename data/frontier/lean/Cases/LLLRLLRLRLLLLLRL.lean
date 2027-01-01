import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLRLLLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2977,-272,12,9⟩,0xff8ffeffefffffffffff97f87e0,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left,.right,.left],by decide⟩,(2,2)⟩
def clock : Nat := 68718927221
def period : Nat := 280

def a0 : Packed := ⟨(2977,-270),.east,0x30301010202030300000000030704040505060503030000010407060606060809080000010406070606070a0a0800000306060607060700000b000003060606060808000000000000050909090000000000⟩
def a64 : Packed := ⟨(2987,-270),.east,0x10100000000000303010102040503000000000307040405070805040400000104070606090a0a0b0900000104060808080a0c0b090000040606090a060700000c000307070708070808000000000303060a09090000000000⟩
def a128 : Packed := ⟨(2981,-266),.west,0x30303030202010100000000030706060504040503000000010407060605070805040400010406070606090a0a0b0900030606060808080a0c0b090003060606090a060700000c000307070708070808000000000303060a09090000000000⟩
def a192 : Packed := ⟨(2983,-270),.west,0x303030302020101030300000307060605050707070300000104070606070a0a060404000104060706070a0a0a0b09000306060608080a0c0c0b090004080808090b0a0a00000c000409090909090b09000000000303060a0a0a0000000000⟩
def a256 : Packed := ⟨(2981,-264),.west,0x30301010202010000000000030704040505040101030300010407060606060707070300010406070606070a0a060404030606060706070a0a0a0b09030606060608080a0c0c0b0900050909090a0b0a0a00000c00040a0a0a0a090b09000000000303060a0a0a0000000000⟩
def a280 : Packed := ⟨(2979,-268),.east,0x30301010202030300000000030704040505060503030300010407060606060809080300010406070606070a0a080604030606060706070a0a0b0d09030606060608080a0c0c0b0900050909090a0b0a0a00000c00040a0a0a0a090b09000000000303060a0a0a0000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a280 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a280 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a280 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLRLLLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRLLLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLRLLLLLRL.blank_if_entry
