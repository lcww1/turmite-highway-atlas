import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLRLRRLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-378,-460,12,11⟩,0x6006c07f0fff7ff3ff1ff0ff0ff07f03f,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.right,.left,.right,.right,.left,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 416492530
def period : Nat := 244

def a0 : Packed := ⟨(-367,-453),.south,0xd000000000000000000000d0c000d0d000000000000000d0c0e0b0d0b0600000000040b0f0b0b0d0b080401000000040b0c0b0d0b08040100000000040a0c08080804010000000000040704050804010000000000000102050604010000000000000000020201010000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-375,-453),.north,0x10e000000000000000000000f0e000e0e000000000000001010100d0e0b0600000000050e130d0c0e0b080401000000050c0c0c0e0b09050100000000040a0d0a0b0a040100000000000407070a0a04010000000000000204070704010000000000000101020201010000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-377,-455),.south,0x10e000000000000000000000f0e000e0e000000000000001010100d0e0d0800000000050e130d0c0e0d0b0602000000050c0c0c0e0b0b070302000000040a0d0a0b0b070401000000000407070a0b07040100000000000205090806040100000000000103050303040100000000000001010101010100000000000000000000000000⟩
def a192 : Packed := ⟨(-377,-459),.south,0x10e000000000000000000000f0e000e0e000000000000001010100d0e0d0800000000050e130d0c0e0d0d0802010100050c0c0c0e0b0d0b0604010000040a0d0a0b0d0b0804010000000407070a0d0b080401000000000205090808080401000000000103050303060401000000000001010101020200000000000000000000000000⟩
def a244 : Packed := ⟨(-369,-455),.south,0x10e000000000000000000000f0e000e0e000000000000001010100d0e0d0800000000050e130d0c0e0d0d0802010100050d0d0c0e0b0d0b0604010000040b0f0b0b0d0b080401000000040b0c0b0d0b08040100000000040a0c0808080401000000000104070405080401000000000001010205060401000000000000000002020101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a244 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a244 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a244 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRRLRLRRLRL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLRLRRLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLRLRRLRL.blank_if_entry
