import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRLLLLLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-345,2001,14,10⟩,0xffc7ff3ffdffffffdfff30fc03f00f0018,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.left,.left,.left,.left,.left,.right,.right,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 31021983692
def period : Nat := 166

def a0 : Packed := ⟨(-332,2006),.north,0x101010100000000000000000001020404020100000000000000010306080806030101010000000104080b0b0b0b06040401000003060a0d0d0d0d0b0b0803010000000d0e000000000d0d0803010000000000000000000f0b0704010000000000000000000d09050200000000000000000000000602000000⟩
def a64 : Packed := ⟨(-340,2008),.north,0x101020200000000000000000001020405040200000000000000010306080909050101010001010205090c0c0d0d08060501000004080c0e0e0e0e0d0d0b05010000000e0f000000000e0f0a0401000000000000000000100d0804010000000000000000000e0b060200000000000000000000000703000000⟩
def a128 : Packed := ⟨(-342,2004),.north,0x10101010000000000000000000102040402010000000000000001020507070502010101000000010306090a0a080303040101010205090c0c0d0d09080703010004080c0e0e0e0e0d0d0c07030100000e0f000000000e0f0a0604010000000000000000100d0905020100000000000000000e0b060200000000000000000000000703000000⟩
def a166 : Packed := ⟨(-333,2007),.north,0x101010100000000000000000001020404020100000000000000010306080806030101010000000104080b0b0b0b06040401010203060a0d0d0d0d0b0b0803010004090d0e0e0e0e0d0d0d08030100000e0f000000000e0f0b0704010000000000000000100d0905020100000000000000000e0b060200000000000000000000000703000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a166 38 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a166 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a166 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRRLLLLLRRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLLLLLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLLLLLRRR.blank_if_entry
