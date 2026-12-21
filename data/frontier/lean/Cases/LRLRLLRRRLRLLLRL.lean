import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLLRRRLRLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-871,-217,11,9⟩,0x1ff7fffffffbff7ffffe7f018,⟨[.left,.right,.left,.right,.left,.left,.right,.right,.right,.left,.right,.left,.left,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 1574153577
def period : Nat := 248

def a0 : Packed := ⟨(-861,-216),.east,0x1010000000000000002020303010000000000000006040304010000000000000c090404040100000000090e0f08080702000000000d00000e0e0701020100000000000000000303000000⟩
def a64 : Packed := ⟨(-865,-212),.east,0x1010000000000000101000203010000000202040401010304010000000706040503040401000000100d05060704010000000a111209090802000000000e00000e0e0701020100000000000000000303000000⟩
def a128 : Packed := ⟨(-867,-214),.east,0x1010000000000000101000203010000000202040605020304010000000706080b05040401000000100d080b0b06020000000a11120b0d0d05010201000e00000f0f0903030301000000000000000404000000⟩
def a192 : Packed := ⟨(-867,-214),.east,0x1010000000000000000000203010000000000000102010304010000000202040706030404010000000706090c06070702000000100d0a0d0d0d070102010a11120c0f0f09040303010e00000f0f0903040401000000000000000404000000⟩
def a248 : Packed := ⟨(-863,-214),.east,0x1010000000000000102020303010000000001030406040304010000000304080c090404040100000007090e0f08080702000000100d0c0f0e0e070102010a11120c0f0f09040303010e00000f0f0903040401000000000000000404000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a248 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a248 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a248 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLLRRRLRLLLRL
#print axioms TurmiteLean.Highways.Frontier.LRLRLLRRRLRLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLLRRRLRLLLRL.blank_if_entry
