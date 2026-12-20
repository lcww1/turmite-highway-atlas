import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRRRLRLRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-255,434,7,7⟩,0xfffff3efcf86,⟨[.left,.left,.left,.left,.left,.right,.right,.right,.left,.right,.left,.right,.left,.right,.right,.left],by decide⟩,(-1,1)⟩
def clock : Nat := 689622800
def period : Nat := 166

def a0 : Packed := ⟨(-250,436),.north,0x3030404050500080c0f000e050000000a080d0300000c0f0408030000000b0e04000000000000010000⟩
def a64 : Packed := ⟨(-252,438),.south,0x1010202010103040709090701080c110310070100000b0b0f0401000d11090c030000000c1107010000000000020100⟩
def a128 : Packed := ⟨(-254,438),.north,0x3030404030304070b0d0d0b03090d1306130b0300000b0c120803000d110a0e040000000c1107010000000000020100⟩
def a166 : Packed := ⟨(-251,437),.north,0x3030404050504080c0f100e05090e150a180d0300000c0f140803000d120b0e040000000c1107010000000000020100⟩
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
end TurmiteLean.Highways.Frontier.LLLLLRRRLRLRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRRLRLRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRRRLRLRLRRL.blank_if_entry
