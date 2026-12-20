import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRRLRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨126,262,8,6⟩,0x3f7fff7f3c18,⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 209281526
def period : Nat := 146

def a0 : Packed := ⟨(133,265),.north,0x4040303000202060b010f0300000b010a0d0f030000000f04040600000000000607000000⟩
def a64 : Packed := ⟨(129,263),.south,0x202010100010104070b09010304080d03150901000c030c0f10040100001005050700000000000708000000⟩
def a128 : Packed := ⟨(129,265),.north,0x4040303000101060b110f030304080f081c0f03000c030d1313060300001006060700000000000708000000⟩
def a146 : Packed := ⟨(132,266),.north,0x4040303000202060b110f0303060b110a1d0f03000c050f1414060300001006060700000000000708000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a146 18 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a146 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a146 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRRLRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRRLRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRRLRLRLLLR.blank_if_entry
