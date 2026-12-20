import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRRLRLLRRLRRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-620,375,8,11⟩,0x3f3f7f7f7fffffffff7f0e,⟨[.left,.right,.left,.right,.right,.right,.left,.right,.left,.left,.right,.right,.left,.right,.right,.right],by decide⟩,(-2,2)⟩
def clock : Nat := 806624352
def period : Nat := 236

def a0 : Packed := ⟨(-614,376),.north,0x10000000000000003010000000000000506010000000003060905010000000a0b0a08060100000d000d0a060100000e0d000b02000000000c0b07020000000000000004010000⟩
def a64 : Packed := ⟨(-616,380),.south,0x10000010100000003010002030100000506020103040103060905020404010a0b0a08080401000d000e0b070200000e0d020d02010201000d0c08040303010000000006040100⟩
def a128 : Packed := ⟨(-614,382),.south,0x10100000000000002030100000000020103040100000003020405030100000508090603040103060b0b080604010a0b0b0a0b0601000d000e0c080200000e0d020d02010201000d0c08040303010000000006040100⟩
def a192 : Packed := ⟨(-618,376),.south,0x10100000000000002030100000000020103040100000004030406040100000609090807060105080c0d0b0a06010c0e0e0c0e0901000f04100c09040100100f020d02020301000d0c08040303010000000006040100⟩
def a236 : Packed := ⟨(-616,378),.north,0x1010000000000000203010000000002010506010000000403060905010000060a0b0a08060105080d100d0a06010c0e0e0d100b02000f04100c0b070200100f030f03030401000d0d09040404010000000006040100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a236 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a236 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a236 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRRLRLLRRLRRR
#print axioms TurmiteLean.Highways.Frontier.LRLRRRLRLLRRLRRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRRLRLLRRLRRR.blank_if_entry
