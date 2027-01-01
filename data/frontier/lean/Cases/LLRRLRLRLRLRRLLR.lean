import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLRLRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1784,-1439,9,8⟩,0x301c3f9ffffbfcfe7f,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.right,.right,.left,.left,.right],by decide⟩,(-1,-1)⟩
def clock : Nat := 36962141912
def period : Nat := 102

def a0 : Packed := ⟨(-1776,-1434),.south,0xe08000000000000000e0c08000000000f0a0a0c0c070200000b0b07090a08040100030707060504040100000204040201010100000001010100000000000000000000000000⟩
def a64 : Packed := ⟨(-1782,-1436),.north,0xf0900000000000000100e0800000000100b0c0e0c080300000b0c080a0c0c070201030707060909070401000204050504040401000001020201010101000000000000000000⟩
def a102 : Packed := ⟨(-1777,-1435),.south,0xf0900000000000000100e0800000000100c0d0e0c080300000c0f0a0a0c0c070201040b0b07090a080401000307070605040401000002040402010101000001010101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a102 38 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a102 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a102 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLRLRRLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRLRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRLRRLLR.blank_if_entry
