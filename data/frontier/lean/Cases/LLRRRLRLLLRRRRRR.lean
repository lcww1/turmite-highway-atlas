import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRLLLRRRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-64,-44,6,5⟩,0x18fff7cf,⟨[.left,.left,.right,.right,.right,.left,.right,.left,.left,.left,.right,.right,.right,.right,.right,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 6946996562
def period : Nat := 58

def a0 : Packed := ⟨(-59,-41),.south,0x8000000060a0a050100010305040100000101010100000000000000⟩
def a58 : Packed := ⟨(-60,-42),.south,0x20a00000008101008030102060a0a0501000103050401000001010101⟩
theorem part0 : band.Leg a0 a58 58 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a58 period :=
  part0
theorem closes : band.checked a0 a58 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRLLLRRRRRR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRLLLRRRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRLLLRRRRRR.blank_if_entry
