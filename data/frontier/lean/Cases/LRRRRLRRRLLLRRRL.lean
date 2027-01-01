import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRRLRRRLLLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-3452,23,10,11⟩,0xff7ffffffffff7c5f0fc370fc18,⟨[.left,.right,.right,.right,.right,.left,.right,.right,.right,.left,.left,.left,.right,.right,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 71649020707
def period : Nat := 256

def a0 : Packed := ⟨(-3446,27),.west,0x101000000000000050603010000000000000e090203030100000000000805070004000000000000000800040101000000000000060403010000000000000507000100000000000005040805000000000000000509000000⟩
def a64 : Packed := ⟨(-3448,29),.east,0x101000000000001050603010000000000070e0b04010101000000100e0705040201000000010a07080004000000000000000900040101000000000000060403010000000000000507000100000000000005040805000000000000000509000000⟩
def a128 : Packed := ⟨(-3446,31),.west,0x1020201000000000001060904010000000000070e0c05030301000000100e0706060704000000010a0708000804010100000000090006040301000000000007070502010000000000070900020100000000000605090600000000000000060a000000⟩
def a192 : Packed := ⟨(-3450,25),.east,0x101000000000001050603010000000001070e09020101010000070f1008030403010000100e0908060705010101010a0708000804020301000000090006040302010000000007070502020100000000070900030401000000000605090702010000000000060a000000⟩
def a256 : Packed := ⟨(-3448,29),.west,0x101000000000001050603010000000001070e09020303010000070f1008050707040000100e0908080808040101010a0708000806040301000000090006050705010000000007070504080500000000070900050905000000000605090904010000000000060a000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a256 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a256 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRRRLRRRLLLRRRL
#print axioms TurmiteLean.Highways.Frontier.LRRRRLRRRLLLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRRLRRRLLLRRRL.blank_if_entry
