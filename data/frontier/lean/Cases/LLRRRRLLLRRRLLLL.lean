import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRRLLLRRRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-287,277,9,5⟩,0x1ffffffffeff,⟨[.left,.left,.right,.right,.right,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left,.left],by decide⟩,(0,2)⟩
def clock : Nat := 140614354
def period : Nat := 180

def a0 : Packed := ⟨(-281,277),.north,0x20202020101000002040808060704010006090a0d0d0c0801⟩
def a64 : Packed := ⟨(-283,277),.south,0x10102020202000001040705050604020001060a0b0a0808060200070c0c0d0d0c0902⟩
def a128 : Packed := ⟨(-285,277),.south,0x101010101010000010204040406040101040806070a0a070101070c0d0c0b0c080200080d0e0f0d0c0902⟩
def a180 : Packed := ⟨(-281,279),.north,0x20202020101000002040808060704010206090a0d0d0c080102080d0e0f0e0d090200080d0e0f0e0d0902⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a180 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a180 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a180 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRRLLLRRRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLLLRRRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRRLLLRRRLLLL.blank_if_entry
