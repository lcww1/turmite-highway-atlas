import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLLRLRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-202,967,12,9⟩,0xffcffcffffffffefff7ff3ff07e,⟨[.left,.left,.left,.left,.right,.left,.left,.right,.left,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 2461909391
def period : Nat := 304

def a0 : Packed := ⟨(-202,969),.east,0x3030303000000000000000003080706040303000000030302060907090b050000000308060407090b0d0907000001070c0906080b090f01000001050c0e0b0807090f0200000000000c010c06080c00⟩
def a64 : Packed := ⟨(-192,969),.east,0x3030303000000000000000003080706040303000000040403070907090b05000000050b090607090b0d0a080000040b0f0a06080b091003000003070d100d0a0a0c110300000000000e030e090b0e00⟩
def a128 : Packed := ⟨(-198,973),.east,0x303020201010000000000000308060605010000000003030206090908040303000003080604070a08090b05000001070c090607090b0d0a080001050c0f0a06080b091003000003070d100d0a0a0c110300000000000e030e090b0e00⟩
def a192 : Packed := ⟨(-192,973),.west,0x303020203030000000201000308060608030000000206040307090a090403030001070c0906080b08090b050001050c0e0b0807090b0d0a080003070c110c06080b091003000003070e110d0a0a0c110300000000000e030e090b0e00⟩
def a256 : Packed := ⟨(-200,971),.west,0x3030303000000000000000003080706040303000000030302060907090b050100000308060407090b0c0704030001070c0906080b080a0b050001050c0e0b0807090b0d0a080003070c110c06080b091003000003070e110d0a0a0c110300000000000e030e090b0e00⟩
def a304 : Packed := ⟨(-200,971),.east,0x3030303000000000000000003080706040303000000030302060907090b050103030308060407090b0d0907080301070c0906080b090f11070001050c0e0b0807090f120b080003070c110c06080c0b1103000003070e110d0a0a0c110300000000000e030e090b0e00⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a304 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a304 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a304 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLLRLRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRLRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRLRLRLLLR.blank_if_entry
