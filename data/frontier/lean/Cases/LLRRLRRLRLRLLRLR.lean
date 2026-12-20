import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-240,-300,6,9⟩,0x83fffffffffff,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.right,.left,.left,.right,.left,.right],by decide⟩,(0,-2)⟩
def clock : Nat := 210415873
def period : Nat := 148

def a0 : Packed := ⟨(-237,-292),.west,0x40000000000030e0a04030c0f0a060203090b080502020508070402010405040200010102020000000000000000000000000000⟩
def a64 : Packed := ⟨(-237,-294),.east,0x5000000000005110c05040e120f0b05040d0f0a080402080b070402010507050200010204040100000101010100000000000000⟩
def a128 : Packed := ⟨(-235,-296),.east,0x5000000000005110c05040e14100b05040e110b0804020b0d08050202080b080502020508070402010405040200010102020000⟩
def a148 : Packed := ⟨(-237,-294),.west,0x5000000000005110c05040f14110c05040f130e0a04030c0f0a060203090b080502020508070402010405040200010102020000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a148 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a148 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a148 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLRLR.blank_if_entry
