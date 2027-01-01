import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLLLLRRRLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2983,38,10,11⟩,0x7f7fdfffffff7ffffffc7e07018,⟨[.left,.right,.left,.right,.left,.left,.left,.left,.right,.right,.right,.left,.right,.left,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 52837884891
def period : Nat := 256

def a0 : Packed := ⟨(-2974,41),.west,0x10100000000010000010303010000000301010403030401000000040406040404010000060b09090904010000000c0f0f0e0a02000000000000000d0503000000000000000000030000000000000000000200000000⟩
def a64 : Packed := ⟨(-2978,41),.east,0x10100000000010000010303010000000301010403030401000000070707050404010000080f0d0d0f08010000000e101014130700000000000000100904000000000000000000030000000000000000000200000000⟩
def a128 : Packed := ⟨(-2978,43),.west,0x101010100000000010002030303020201000301030704040603010000070809060606020000080f0d0d1009030200000e101014150903020000000000100a07040200000000000000050301000000000000000301000000⟩
def a192 : Packed := ⟨(-2982,45),.west,0x1010000000101010100020301010002030303020403010302050805050704010000090b0c0b0b0902000008100e0f150d050300000e101014160a04030000000000100a08050200000000000000050301000000000000000301000000⟩
def a256 : Packed := ⟨(-2976,43),.west,0x10100000001010000010303010000020301010403030401020103040406040404010403060b090909040100000a0c0f0f0e0a02000008100e10160d050300000e101014160a04030000000000100a08050200000000000000050301000000000000000301000000⟩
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
end TurmiteLean.Highways.Frontier.LRLRLLLLRRRLRLLL
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLLRRRLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLLRRRLRLLL.blank_if_entry
