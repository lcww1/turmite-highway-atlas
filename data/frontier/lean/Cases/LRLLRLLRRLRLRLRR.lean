import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLLRRLRLRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1664,-346,8,8⟩,0x3cfeff7fffff7f3f,⟨[.left,.right,.left,.left,.right,.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 9613421982
def period : Nat := 228

def a0 : Packed := ⟨(-1659,-339),.south,0x8050200000008080f07020000000e06050a03010000000d0e09050200000204040304020000000000000101000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1659,-341),.north,0x9060200000008080f08030000000e06060d05010000000e14110802000003070c0c07020000010204040201000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1661,-343),.south,0xa0703010000090a1009060301000f08080f08040100000e16150b04010003070d0e09050301010204040304030100000000000101000000000000000000⟩
def a192 : Packed := ⟨(-1663,-341),.north,0xa0703010000090a1009060301000f08080f08040100000e16170e06020003070e14120903010103070c0c07030100010204040201000000000000000000⟩
def a228 : Packed := ⟨(-1661,-341),.south,0xa0703010000090a100a070301000f090a1008050200000f18180f07020003070e16150a03010103070d0e09050200010204040304020000000000000101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a228 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a228 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a228 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRLLRRLRLRLRR
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLRRLRLRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLLRRLRLRLRR.blank_if_entry
