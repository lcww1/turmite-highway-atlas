import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRLLLRLLRLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨1416,2446,9,10⟩,0x7e3f3f9fcffffffffffcc0,⟨[.left,.right,.left,.right,.left,.left,.left,.right,.left,.left,.right,.left,.right,.right,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 44611980183
def period : Nat := 236

def a0 : Packed := ⟨(1424,2447),.west,0x1000000000000000003010000000000000007030202010000060b070406030100000b0c09080702000000090a010d07020000000d0d000d070301000000020b000000000000⟩
def a64 : Packed := ⟨(1420,2449),.east,0x101000000000001000203010000000003020103040100000007040305050100070c07040a090300000c0e0a090a070200000a0b020e07030100000e0d000d070301000000020b000000000000⟩
def a128 : Packed := ⟨(1418,2449),.east,0x101000000000001010303010000000003040303040100000008060406060100070c08060b0b0601000c0f0c0a0c0b0603010a0c040f09070503010e0d000e080403010000020b000000000000⟩
def a192 : Packed := ⟨(1420,2449),.east,0x101000000000002020303020201000005070404060301000009090707070200070c08080e0c0702000c0f0d0d0f0d0703010a0d07120b080503010e0f030f080403010000030c000000000000⟩
def a236 : Packed := ⟨(1422,2449),.west,0x101000000000000000203010000000000020607030202010000060b070406030100000b0c0908070200070d090a110d0702000d110d0d100d0703010b0e07120b080503010e0f030f080403010000030c000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a236 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a236 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a236 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRLLLRLLRLRRLL
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLRLLRLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRLLLRLLRLRRLL.blank_if_entry
