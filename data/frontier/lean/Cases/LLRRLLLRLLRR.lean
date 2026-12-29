import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLRLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨235,432,9,9⟩,0x1f0fc7f3f9ff7f9fc7818,⟨[.left,.left,.right,.right,.left,.left,.left,.right,.left,.left,.right,.right],by decide⟩,(2,2)⟩
def clock : Nat := 402435910
def period : Nat := 236

def a0 : Packed := ⟨(237,433),.north,0x101010100000000010206060200000000010409020a0301000001040a05070b030000010208050a0b020000000103000a0000000000000105000000⟩
def a64 : Packed := ⟨(241,437),.north,0x1010101000000000001060602010000000002080d09030000000104070d060b0301000102050c07080b030000010209070b0b020000000103010b0000000000000105000000⟩
def a128 : Packed := ⟨(239,435),.north,0x10101010000000001020708030100000001040b110b0300000001040b13090d050200010207100b0c0f05000001020a090d0d030000000103010b0000000000000105000000⟩
def a192 : Packed := ⟨(241,437),.south,0x1010101000000000001060602010000000002080d09030100000002060d120b0300000001050c140b0e050200010209140e0d0f05000001030d0b0d0d030000000105030b0000000000000206000000⟩
def a236 : Packed := ⟨(239,435),.north,0x1010101000000000102060602010000000104090e0a0301000001040a11130b03000001020811160b0e05020001030c160e0d0f05000001050f0b0d0d030000000206030b0000000000000206000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRLLLRLLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLRLLRR.blank_if_entry
