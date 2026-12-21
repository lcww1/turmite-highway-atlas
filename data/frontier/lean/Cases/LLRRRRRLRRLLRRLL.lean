import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRRLRRLLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-584,-833,9,11⟩,0x181e1f8fe7fbfffffffffffff,⟨[.left,.left,.right,.right,.right,.right,.right,.left,.right,.right,.left,.left,.right,.right,.left,.left],by decide⟩,(0,-2)⟩
def clock : Nat := 5212673390
def period : Nat := 268

def a0 : Packed := ⟨(-579,-823),.south,0x2010000000000000c01000200000000020a0f0f010200000002080e0e000102000002080c0c0e00010c0001070c0a0b0b0b090201050a080606050401000104060303040201000001010101010100000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-577,-827),.south,0x4030000000000000e04020300000000040e12100203000000040c110f000203000002090e0e0f00020d0001070d0d0d0b0c0a0201050a0a0908060401000104060505040201000001010101010100000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-579,-831),.north,0x4030000000000000e04020300000000040e12100203000000040c110f0002030000020a0f0f1000020d0002080e0e0e0e0e0a0202070b0a0a0c0c0701000206080808080501000002030404020100000000010101010000000000000000000000⟩
def a192 : Packed := ⟨(-579,-829),.north,0x4030000000000000e04020300000000040e12100203000000040c110f0002030000020a0f0f1000020d0002080e0e0f0f100c0202080c0b0c0e0f0a0201070c0a0909090702010508050505030200000101020202020000000000000000000000⟩
def a256 : Packed := ⟨(-581,-827),.south,0x4030000000000000e04020300000000040e12100203000000040c110f0003040000020a0f0f1001040e0002080e0e1011120e0302080c0c0e10110c0301070c0a0b0b0b090201050a080606050401000104060303040201000001010101010100⟩
def a268 : Packed := ⟨(-579,-825),.south,0x4030000000000000e04030400000000040e12110404000000040c11100204040000020a0f0f1102040e0002080e0e1011120e0302080c0c0e10110c0301070c0a0b0b0b090201050a080606050401000104060303040201000001010101010100⟩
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
end TurmiteLean.Highways.Frontier.LLRRRRRLRRLLRRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRRRLRRLLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRRLRRLLRRLL.blank_if_entry
