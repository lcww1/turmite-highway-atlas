import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRRLRLLLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-204,-780,9,6⟩,0x71fe7fffffe7f,⟨[.left,.left,.right,.left,.right,.right,.right,.left,.right,.left,.left,.left,.right,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 648026412
def period : Nat := 168

def a0 : Packed := ⟨(-196,-776),.south,0x90704000000060b08030706020000000505030405020000000101020202020000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-198,-778),.north,0xc0b05000000070d0b0a0e09030000000708070707040000000101030303050200000001010101020200000000000000000000⟩
def a128 : Packed := ⟨(-204,-778),.south,0xc0b05000000070e0d0b100b040100000a0d0b0a09060201020506080503060300020202040301020200000000010100000000⟩
def a168 : Packed := ⟨(-198,-778),.south,0xc0b05000000070e0d0b100b040100000a0e0d0b090704020205060b0803070602020202050503040502000000010102020202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a168 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a168 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a168 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRRLRLLLRRLL
#print axioms TurmiteLean.Highways.Frontier.LLRLRRRLRLLLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRRLRLLLRRLL.blank_if_entry
