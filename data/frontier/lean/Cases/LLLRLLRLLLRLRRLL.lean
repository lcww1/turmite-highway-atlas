import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLLLRLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨435,-637,11,9⟩,0x7fffffffffe7fcff1fe3fe7ec,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.left,.left,.right,.left,.right,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 956172178
def period : Nat := 296

def a0 : Packed := ⟨(435,-629),.south,0x40707070708080d0f000003060606070a0b0c01000001040607060a0e0f0000000104070606090f000000000307040406090e00000000030301010304000000000000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(443,-633),.south,0x40707070708090f10000003060606070a0d0f02000001040607060b0f1001000203040706070a0f0000000205070606070a0e00000003070404060605000000000303010103030000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(441,-635),.south,0x50808080708090f10000104070707080a0d0f02000104060607070c0f1001000306060706070b100000000306070606070b0f00000003070606060706000000000303030506070300000000000000030303030000000000000000000000000000⟩
def a192 : Packed := ⟨(445,-631),.south,0x304070908080708090f10040808080707080a0d0f02030606060607070c0f1001030606060706070b100000010406070606070b0f00000104070606060706000000030704040606070300000003030101030303030000000000000000000000000000⟩
def a256 : Packed := ⟨(439,-633),.north,0x304070908080708090f10040909090807080a0d0f02040707070708070c0f1001030606060707080c1100000104060706070a0e1000000104070606090d090000000307040406090d0600000003030101030406080300000000000000000003030000⟩
def a296 : Packed := ⟨(437,-631),.south,0x30407090808090b0b10100409090908070a0e101002040707070708080d0f100103060606070a0b0c11000001040607060a0e0f1000000104070606090f0b0000000307040406090e0700000003030101030406080300000000000000000003030000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a296 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a296 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a296 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLLLRLRRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLRLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLRLRRLL.blank_if_entry
