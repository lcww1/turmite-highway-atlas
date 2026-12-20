import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRRRRLRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-217,252,8,9⟩,0x3f7f7f7f7ef8f06040,⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.right,.right,.left,.left,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 112791765
def period : Nat := 300

def a0 : Packed := ⟨(-211,252),.west,0x2050503030000000a00040f03000000050c0d0f030000070f0002060000000f0104070000000000050800000000000009000000000000⟩
def a64 : Packed := ⟨(-213,258),.east,0x202020200000206080c0b0200000a0106160b020000050c0e10050200070f0003070000000f010508000000000006090000000000000a000000000000⟩
def a128 : Packed := ⟨(-213,256),.east,0x202050503030000040a10140f0300000a030c1d0f030000050c0f12060300070f0003070000000f010508000000000006090000000000000a000000000000⟩
def a192 : Packed := ⟨(-217,260),.west,0x202020100020206080a090100040a1116140801000b040c1e10040100070e101307030007110305080000000f020709000000000006090000000000000a000000000000⟩
def a256 : Packed := ⟨(-215,260),.west,0x202040303030002040a0e110e0300040a131b1b0e03000b040c1f11060300070e101307030007110305080000000f020709000000000006090000000000000a000000000000⟩
def a300 : Packed := ⟨(-213,254),.west,0x202050503030003050a10140f0300050d151c1d0f03000b070f2012060300080f11140703000813040508000000100409090000000000070a0000000000000a000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a300 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a300 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a300 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRRRRLRRLLR
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRRRRLRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRRRRLRRLLR.blank_if_entry
