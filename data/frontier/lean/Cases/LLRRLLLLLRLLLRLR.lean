import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLLLRLLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-156,-604,5,7⟩,0x3bffffdef,⟨[.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.left,.left,.left,.right,.left,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 1502902212
def period : Nat := 78

def a0 : Packed := ⟨(-154,-598),.south,0x30000000205010000090e0201000d03090100020909010000010101000000000000⟩
def a64 : Packed := ⟨(-154,-602),.north,0x401000003060100000a100301000e080d0201030c12090100020909010001010101⟩
def a78 : Packed := ⟨(-155,-599),.south,0x402010003080300000a120501000e090e0201030d13090100020909010001010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a78 14 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a78 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a78 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLLLRLLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLRLLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLRLLLRLR.blank_if_entry
