import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRRLLRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1296,1892,11,11⟩,0x1ffbff7feffffefffffcff17c1f0300,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.right,.right,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 15235651634
def period : Nat := 240

def a0 : Packed := ⟨(-1291,1893),.north,0x101010300000000000000010404040500000102020202050002030000030505050404030404000003050708070705000000000204090c0a0a00000000000205080a0b0000000000000103060700000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1291,1895),.south,0x10101030000010100000001040404050001030404040406000203000004080808080704040400000306090a0a0a060000000003060a0c0b0b00000000000408090a0b0000000000010304070800000000000001010000000000000000⟩
def a128 : Packed := ⟨(-1289,1897),.north,0x101010100000000000000010302020400000101010101020404060700010405050504060005060001070a090909080506050001060a0b0b0b0b070000000004070b0e0c0b00000000000408090b0c0000000000010304070800000000000001010000000000000000⟩
def a192 : Packed := ⟨(-1293,1901),.south,0x101010303010000000000010302030502000101010101020302030500010303030302020404060701020507070705060005060102080c0a0a0a080506050103070a0b0b0b0b070000010104070b0e0c0b00000000000408090b0c0000000000010304070800000000000001010000000000000000⟩
def a240 : Packed := ⟨(-1289,1895),.north,0x101010303010000000000010404040502000102020202050602030500030505050404030404060703050708070705060005060204090c0a0a0a080506050205080a0b0b0b0b070000010306070b0e0c0b00000000000509090b0c0000000000010304070800000000000001010000000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a240 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a240 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a240 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLLRRRLLRRRR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLRRRR.blank_if_entry
