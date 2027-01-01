import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRRRLRLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2002,-202,9,9⟩,0x7f7fbfcfeff7fffdfe3f,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.right,.right,.left,.right,.left,.left,.right,.right],by decide⟩,(-2,0)⟩
def clock : Nat := 30982681136
def period : Nat := 212

def a0 : Packed := ⟨(-1994,-200),.south,0x402010100000000000a0804010000000000000b0502010100000002000907040100000009050d090401000002010d090502010000000505040201000000000000010100000000⟩
def a64 : Packed := ⟨(-2000,-198),.north,0x1010000000000000504020100000000000b0a05020100000000000d0804020100000003020c0a05010000000a07110c0603000003020f0c0704020000000606050402000000000000020200000000⟩
def a128 : Packed := ⟨(-1998,-200),.south,0x1010000000000000504020100000000000b0a07050200000000000d0a07040201010003020c0b07050401000a07120f0907040103020f0d0907050201000606050504020100000000020201010000⟩
def a192 : Packed := ⟨(-1998,-198),.south,0x2020000000000000505040201010000000b0b0a080401000000000e0e0b050201010003020e0d09070401000a0915120d090401030312100c09050201000707050504020100000000020201010000⟩
def a212 : Packed := ⟨(-1996,-200),.south,0x2020000000000000505040201010000000b0b0a080401000000000f0f0b05020101000303121009070401000a0a19150d090401030312110d09050201000707050504020100000000020201010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRRRRLRLLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRRRLRLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRRRLRLLRR.blank_if_entry
