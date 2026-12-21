import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRRLLLRRLRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1346,-116,11,11⟩,0x381f07f1ffffffffff7fffffff9ff,⟨[.left,.right,.left,.left,.right,.right,.left,.left,.left,.right,.right,.left,.right,.left,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 6309455090
def period : Nat := 292

def a0 : Packed := ⟨(-1341,-107),.south,0x1000000000000000004030100000000000000080501000000000000000f0d0602020100000f0b0b090a09060401000007090b060508070401000004060705030304030100000004030100000101000000000101000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1341,-113),.north,0x1000000000000000005050200000000000000090704020000000000000f0f0904030100000f0b0b090c0c070401000007090b07080b080401000004060707070505050200000004030303010204020000000101010101010101000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-1337,-113),.south,0x10000000000000000050502000000000000000907040200000000000011120a0403010000100d0d0d100d0704010000080e1109090d0a05010000040b0d08080707060200000005050404020204020000000101010101010101000000000000000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(-1343,-113),.south,0x10000000000000000050502000000000000000907040200000000000011120a0403010000100d0d0d100d0704010000080e1109090e0c06020201040b0e0909090a090604010006060506040407070401000101010202020304030100000000000000000101000000000000000000000000⟩
def a256 : Packed := ⟨(-1337,-111),.north,0x10000000000000000050502000000000000000907040200000000000011120a0403010000110e0d0d100d07040100000a101109090e0c06020201050d0f0b0b090a09060401000607090b060508070401010304060705030304030101020304030100000101000000000101000000000000⟩
def a292 : Packed := ⟨(-1343,-109),.south,0x20201000000000000050505040100000000000907040504010000000011120a0404030100110e0e0e110e08050100000a11120a0a0f0d06020201050d0f0b0b090a09060401000607090b060508070401010304060705030304030101020304030100000101000000000101000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a292 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a292 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a292 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLRRLLLRRLRLRL
#print axioms TurmiteLean.Highways.Frontier.LRLLRRLLLRRLRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRRLLLRRLRLRL.blank_if_entry
