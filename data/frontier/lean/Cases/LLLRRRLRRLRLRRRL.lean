import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRLRRLRLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-711,-200,8,11⟩,0x3078fc3e3f7f7f7fffff7f,⟨[.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.right,.left,.right,.right,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 1266077032
def period : Nat := 236

def a0 : Packed := ⟨(-704,-192),.south,0x100000000000006030000000000030d08030000000000000d0402000000000000080401000000000d0b07010000000c0b08070300000006070604030000010101020200000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-706,-196),.north,0x201000000000007050201000000040e09050100000000000d0503000000000000080502000000000d0b08030100000d0d0a0905010000080b0a07050100010203050502010000000101010100000000000000000000⟩
def a128 : Packed := ⟨(-708,-196),.north,0x201000000000007050201000000040e09050100000000000d05030000000000010a0703000000010f0f0b0402000010110c0a060200000b0f0c08070300010307090604030000000303020200000000000000000000⟩
def a192 : Packed := ⟨(-708,-198),.north,0x201000000000007050201000000040e09050100000000000d05030000000000010a0703000000010f0f0b0402000010110f0e070301000c100f0c0905010205090b0907050101020506060502010001010101010100⟩
def a236 : Packed := ⟨(-706,-194),.south,0x201000000000007050201000000040e09050100000000000e06030000000000030d08030000000111130d0402000010111110080401000c10100d0b07010205090c0b08070301020506070604030001010101020200⟩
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
end TurmiteLean.Highways.Frontier.LLLRRRLRRLRLRRRL
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRLRLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRLRRLRLRRRL.blank_if_entry
