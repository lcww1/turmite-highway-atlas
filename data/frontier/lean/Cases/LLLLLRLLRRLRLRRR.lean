import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLLRRLRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-182,-360,12,8⟩,0x3703feffffffffcffcff0ff0,⟨[.left,.left,.left,.left,.left,.right,.left,.left,.right,.right,.left,.right,.left,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 134350422
def period : Nat := 296

def a0 : Packed := ⟨(-177,-353),.south,0x3030009020c00000000000003090b0e0707010c0700000001060f06040f0a080500000001060f0f0b0905020000000003090806040303000000000003030101000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-173,-359),.south,0x303000a030c00000000000003090c100807010c0700000001061009060f0a0805000000010812120d09050200000000050f0f0a050303000000000107080604000000000000000101010100000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-181,-355),.south,0x303000a040d00000000000003090c110a0a030d080000000207120c08110c0905000003050a15150e090502000000030910110c050303000000000309080705000000000000000303010100000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-173,-357),.north,0x303000a040d00000000000003090c110a0a030d080000000207120c08110c0a09030003060c1716100c0703030300030b14130d08070500000000050d0b0805010100000000000505020200000000000000000000000000000000000000⟩
def a256 : Packed := ⟨(-171,-359),.north,0x303000a040d00000000000003090c110a0a030d080000000207120c08110c0a09030005080c1717110c0703030300050e15140f0a080500000000050f0f0b09050200000000020808060403030000000000030301010000000000000000⟩
def a296 : Packed := ⟨(-175,-355),.south,0x505000a040d000000000000050c0d110a0a030d080003030409120c08110c0a090303090b0e1717110c0703030301060f16140f0a080500000001060f0f0b09050200000000030908060403030000000000030301010000000000000000⟩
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
end TurmiteLean.Highways.Frontier.LLLLLRLLRRLRLRRR
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLRRLRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLLRRLRLRRR.blank_if_entry
