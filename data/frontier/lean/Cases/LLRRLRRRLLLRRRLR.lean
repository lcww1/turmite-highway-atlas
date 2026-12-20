import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRLLLRRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-97,-557,10,9⟩,0xc0ff3fcfffffffffffffff,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.left,.left,.left,.right,.right,.right,.left,.right],by decide⟩,(0,-2)⟩
def clock : Nat := 685939320
def period : Nat := 204

def a0 : Packed := ⟨(-92,-550),.south,0xb0f0000000000000104080c0e0e0e0a0000010205090c0c0c0a000000010205090b0b0804010000010205070705020100000001020404020100000000000101010100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-92,-554),.south,0xb0f0000000000000104080e110f0f0b00000102060c0e0d0e0b000000010306090c0d09050200000102070a0a08040200000001030608060200000000000102040401000000000000010101010000000000000000000000⟩
def a128 : Packed := ⟨(-90,-552),.north,0xb0f0000000000000205090f110f0f0b00000204070d100f0f0b0000000204080d0e0e0a050200010405090c0c09040200010102060a0a060200000000010405050401000000000101020201010000000000000000000000⟩
def a192 : Packed := ⟨(-92,-552),.north,0xc1000000000000002060b10110f0f0b00000206090d100f0f0b00000104070a0d0e0e0a0502010205090c0c0c0a050200010205090b0b080401000001020507070502010000000102040402010000000000010101010000⟩
def a204 : Packed := ⟨(-92,-552),.south,0xc1000000000000002070c10110f0f0b000002070b0f110f0f0b00000104080c0e0e0e0a0502010205090c0c0c0a050200010205090b0b080401000001020507070502010000000102040402010000000000010101010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a204 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a204 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a204 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRRLLLRRRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLLLRRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLLLRRRLR.blank_if_entry
