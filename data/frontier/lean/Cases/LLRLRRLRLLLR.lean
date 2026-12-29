import Propagation

namespace TurmiteLean.Highways.Frontier.LLRLRRLRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-413,-515,12,9⟩,0x660fe1ff1ff7ffffffffffffff,⟨[.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.left,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 570520945
def period : Nat := 224

def a0 : Packed := ⟨(-405,-510),.west,0x9090000000000000000000607070605020000000000060406050202020000000000060303050200000000000808040201020200000000030407040100000000000000010102020000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-409,-512),.east,0xa0a0000020200000000000708090907050200000000070506070706050200000000090604060502020200000808060502020301000000030407040100000001000000010102020000000000000000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-403,-514),.west,0xa0a0000020200000000000708090907050200000000070506070706050200000000090604060502020200000909070703030502000000040508060302010202000000020304050301000000000000020403030502000000000000020201010202000000000000⟩
def a192 : Packed := ⟨(-413,-510),.west,0xa0a00000202000000000007080a0a07060300000000070507080909080400000000090705060707050300000909070906040604010000040509070505020202000000020405070603010000000000020503040704010000000000020201010202000000000000⟩
def a224 : Packed := ⟨(-407,-512),.west,0xa0a00000202000000000007080a0a07060300000000070507080909080400000000090705060707060502000909070906040605020202040509080706030305020000020405080804020102020000020503040704010000000000020201010202000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a224 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a224 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a224 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRLRRLRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRLRRLRLLLR.blank_if_entry
