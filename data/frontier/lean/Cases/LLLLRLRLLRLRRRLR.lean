import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLRLLRLRRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨793,710,8,7⟩,0xfcfcf8fcfeff18,⟨[.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.left,.right,.right,.right,.left,.right],by decide⟩,(1,1)⟩
def clock : Nat := 6533311350
def period : Nat := 134

def a0 : Packed := ⟨(793,711),.north,0x2020200000000020407000000000204090d0b00000002070e02000c000002070c0408030d0000000701000000⟩
def a64 : Packed := ⟨(797,711),.north,0x20204040200000002070a0a00000000040a0f100c000000040a1205010d000002070e0608040e0000000802000000⟩
def a128 : Packed := ⟨(797,711),.north,0x2020202000000020407070400000204090d0b00000002070e12100c000002070c1407020d00020407100909040e0000000903000000⟩
def a134 : Packed := ⟨(794,712),.north,0x2020202000000020407070400000204090d0b00000002070e12100c000002070c1408030d00020407110a0a050e0000000903000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a134 6 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a134 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a134 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLRLLRLRRRLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLRLRRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLRLLRLRRRLR.blank_if_entry
