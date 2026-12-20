import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRRLLLRRRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨481,48,11,11⟩,0x18378ff3f8ff3fc7f8ff1fe3fc7f8,⟨[.left,.left,.left,.right,.left,.right,.right,.right,.left,.left,.left,.right,.right,.right,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 380681730
def period : Nat := 292

def a0 : Packed := ⟨(481,57),.south,0xd0700000000000004000b040d040000000202050a0f09050c0000000206060c0401000000000002060b010f0b000000000304070e0d0a00000000000307090808080000000000030805040404000000000003030101010100000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(485,55),.north,0xe0800000000000004000c0511080000000304060a110b080f000000040a090d0704000000000004080d04110c000000000305080f0f0b000000000003070a0909090000000000030805040404000000000003030101010100000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(487,51),.north,0xe0800000000000105000d0611080000000305080c130c080f000000040a0a110a04000000000004080d07140c0000000003050a12110c000000000004090d0c0a090000000000040b08060504000000000003050503010100000000000001010000000000000000000000000000000000⟩
def a192 : Packed := ⟨(489,51),.south,0xe0800000000000105000d0611080000000305080c130c080f000000040a0a110a04000000000004080d07140c0000000003050b13110c0000000001050a100f0b090000000001060d0c090605000000000308080807040200000000030303030303000000000000000000000000000000⟩
def a256 : Packed := ⟨(489,53),.south,0xe0800000000000105000d0611080000000305080c130c080f000000040a0a110a04000000020204080d07140c0000000205050b13110c0000000002060b110f0b090000000304070e0d0a0605000000030709080808050200000003080504040406020000000303010101010202000000⟩
def a292 : Packed := ⟨(483,55),.south,0xe0800000000000105000f0912080000000305080d1710090f000000040b0b140d040000000202050a0f09150c0000000206060c14110c0000000002060b110f0b090000000304070e0d0a0605000000030709080808050200000003080504040406020000000303010101010202000000⟩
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
end TurmiteLean.Highways.Frontier.LLLRLRRRLLLRRRRR
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRLLLRRRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRRLLLRRRRR.blank_if_entry
