import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLLLRLLRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨668,-172,8,7⟩,0x1ffffffefefefc,⟨[.left,.left,.right,.left,.left,.left,.right,.left,.left,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(1,-1)⟩
def clock : Nat := 445826376
def period : Nat := 106

def a0 : Packed := ⟨(668,-166),.south,0x80a0c0203000204070b0f000d000001040b0e0b070000020506070600000002040301010000000001010000000000000000000000⟩
def a64 : Packed := ⟨(672,-168),.north,0x80a0c0304000205080b10010d000003080e0f0b070000030a0d0b0700000205060706030000020403010101000000010100000000⟩
def a106 : Packed := ⟨(669,-167),.south,0x90b0d04040205080a0c12030e0204070b0f100d080001040b0e0b0700000205060706030000020403010101000000010100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a106 42 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a106 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a106 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLLLRLLRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRLLRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLLLRLLRLRLLLR.blank_if_entry
