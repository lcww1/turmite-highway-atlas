import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-94,403,11,10⟩,0x3fffffffeffdffbff3fef9ff3006,⟨[.left,.right,.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 132181200
def period : Nat := 232

def a0 : Packed := ⟨(-84,404),.north,0x1010101010100000000000004020204030100000000000506080906020000000000060a0c0806040000000000000d0b08070500000000000f0a0a0a0600000100000f0d0909060100000100000000000000000000000000⟩
def a64 : Packed := ⟨(-90,410),.north,0x10202020202020100000000050505050605010000000005090c0b09050100000000060b0e0a08060100000000000d0b0908050000000000100b0b0c070000010000100e0a0a070200000100000000000000000000000000⟩
def a128 : Packed := ⟨(-92,404),.north,0x1010000000000000000010303010000010202020203060602000000050505050606060400000005090c0b09060604000000060b0e0a09080503000000000d0b0909060102010000100b0b0c070000020100100e0a0a070200000201000000000000000000010100⟩
def a192 : Packed := ⟨(-84,412),.north,0x101000001010000000102030301010303010000010404040607080602000000050506090b08060400000005090d0c0b080705000000060b0e0a0a0a0604020100000d0b0909060103030100100b0b0c070000030200100e0a0a070200000302000000000000000000010100⟩
def a232 : Packed := ⟨(-86,406),.north,0x10101010101010100000002040404020204030100000205050506080906020000000606060a0c080604000000070b0e0d0b080705000000070d0f0a0a0a0604020100000f0d0909060103030100100d0d0c070000030200100e0a0a070200000302000000000000000000010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a232 40 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a232 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a232 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRLL
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRLL.blank_if_entry
