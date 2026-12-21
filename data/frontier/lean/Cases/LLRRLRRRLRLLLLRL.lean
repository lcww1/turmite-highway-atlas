import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRLRLLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-36,845,12,10⟩,0xfffffffffffffff7ff1ff1ff0ff01e,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.left,.right,.left,.left,.left,.left,.right,.left],by decide⟩,(0,2)⟩
def clock : Nat := 2257224590
def period : Nat := 212

def a0 : Packed := ⟨(-33,845),.north,0x1010202000000000000000001040504020000000000000002060906030200000000000004080a07040302000000000000000c07040403020000000000000c0a07070503020000000000000c0c0a0504030200000000000000000808060400⟩
def a64 : Packed := ⟨(-27,853),.north,0x1020302000000000000000102050604020000000000000104080a06030200000000000005090b08040302000000000000000e0a060503020101000000000e0e0b090605040100000000000e0e0b070806020000000000000000090b080400⟩
def a128 : Packed := ⟨(-33,847),.south,0x1010101000000000000000001040402010000000000000002050705020100000000000204070806040201000000000205090b06040402010000000005090b08040404020100000000000e0a060504040201000000000e0e0b090605040100000000000e0e0b070806020000000000000000090b080400⟩
def a192 : Packed := ⟨(-29,853),.south,0x1010202000000000000000001040503010000000000000002060906020100000000000204080a07040201000000000205090c07040402010000000005090c0a070705020100000000000e0c0c0a05040201000000000e0e0e0c0808050201000000000e0e0c090a08040100000000000000090b090500⟩
def a212 : Packed := ⟨(-33,847),.north,0x1010202000000000000000001040504020000000000000002060906030200000000000204080a07040302000000000205090c07040403020000000005090c0a070705030200000000000e0c0c0a05040302000000000e0e0e0c0808060402000000000e0e0c090b09050200000000000000090b090500⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRRLRLLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRLLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRLLLLRL.blank_if_entry
