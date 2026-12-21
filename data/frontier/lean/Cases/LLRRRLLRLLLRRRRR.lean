import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨755,-815,11,9⟩,0x601e07f9ff7fefffffffffff,⟨[.left,.left,.right,.right,.right,.left,.left,.right,.left,.left,.left,.right,.right,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 2693244658
def period : Nat := 240

def a0 : Packed := ⟨(757,-809),.south,0x106000000000000000001030b000000000000000102070c0a08070900000001040808060507090000000104040405060608000000010101020404040505000000000001010101010100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(757,-813),.north,0x106000000000000000001030b000000000000000103080d0c09080a00000001060b0b0907090a0000000207080706070809000000020303040606060605000000000002030303020100000000000000000101000000000000000000000000⟩
def a128 : Packed := ⟨(755,-813),.south,0x207000000000000000001060f0100000000000001040c100d0a080a00000102080d0b09080a0a0000010408080707090909000001040404050708070706000101010204040405030100000000010101010101000000000000000000000000⟩
def a192 : Packed := ⟨(757,-813),.north,0x207000000000000000001060f0100000000000001050d100d0a080a000001030a0f0c09080a0a000001060b0a0807090909000002070806050709090806000203030406060809050200000000020303040402000000000000000000000000⟩
def a240 : Packed := ⟨(759,-811),.south,0x207000000000000000002070f0100000000000001060f110d0a080a000001030b100d0a080a0a000102070c0a080709090900010408080605070909080601040404050606080a060201010102040404050504010000000101010101010101⟩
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
end TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRRRR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLLRRRRR.blank_if_entry
