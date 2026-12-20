import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRRLRRRLRRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-33,344,11,9⟩,0xff3fe7fdfffffffe7dc1f818,⟨[.left,.right,.right,.right,.right,.left,.right,.right,.right,.left,.right,.right,.right,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 117617897
def period : Nat := 292

def a0 : Packed := ⟨(-25,346),.west,0x5050303010000000000060b0a07070400000000080e0d0a0808040101000001030f090806040301000000000c090605070001000000000000000504080500000000000000000509000000⟩
def a64 : Packed := ⟨(-29,348),.east,0x1010101000000000005060404030100000000080e0b070705010101000911110c080804030301000204120c0807060402010000000e0a060709000201000000000000060509060000000000000000060a000000⟩
def a128 : Packed := ⟨(-31,346),.east,0x1010101010100000000000103040403010000000005060607070501010100080e0b080808040203010911110c080806040302010204120c0807070502020100000e0a060709000304010000000000060509070201000000000000060a000000⟩
def a192 : Packed := ⟨(-27,352),.east,0x1010203030100000000000103060707040000000005060608080804010100080e0b080808060403010911110c080806050705010204120c0807070504080500000e0a060709000509050000000000060509090401000000000000060a000000⟩
def a256 : Packed := ⟨(-25,350),.east,0x10404030301000000000106090807070400000000070d0b09080804010100080f0f0c0908060403010911130f0a0906050705010204140f0a08070504080500000e0c080709000509050000000000060509090401000000000000060a000000⟩
def a292 : Packed := ⟨(-27,348),.west,0x105050303010000000001060b0a07070400000000080e0d0a0808040101000911130f090806040301091215130c090605070501020415110b08070504080500000e0d090709000509050000000000060509090401000000000000060a000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a292 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a292 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a292 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRRRLRRRLRRRLRL
#print axioms TurmiteLean.Highways.Frontier.LRRRRLRRRLRRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRRLRRRLRRRLRL.blank_if_entry
