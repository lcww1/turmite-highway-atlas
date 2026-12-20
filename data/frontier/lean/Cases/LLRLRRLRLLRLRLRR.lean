import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLLRLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-330,-465,6,6⟩,0x3beffffdf,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.left,.right,.left,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 344267005
def period : Nat := 152

def a0 : Packed := ⟨(-327,-460),.west,0x3000000010e060100000a0a06010000030302000000000000000000000000000000⟩
def a64 : Packed := ⟨(-327,-464),.west,0x40000000211090200000d110d050100070a09050100020302020000000000000000⟩
def a128 : Packed := ⟨(-327,-464),.west,0x402020002110a0502000d1110090200070b0f0d0501020507090501000101020200⟩
def a152 : Packed := ⟨(-329,-462),.west,0x402020002110a0603000d12110b0300070d110e060102070a0a0601000203030200⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a152 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a152 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a152 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLLRLRLRR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLRLRLRR.blank_if_entry
