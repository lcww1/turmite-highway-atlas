import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨108,-507,11,11⟩,0x383f07b0ff1fe3fd7feffdffffdffc,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.left,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 275564001
def period : Nat := 236

def a0 : Packed := ⟨(109,-502),.east,0x50304000000000000000304020400000000000000010400030500000000000001040504070a000000000001010204070a000000000000000205080c00070000000000020507090806000000000002050504050300000000000103030202010000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(111,-502),.west,0x503040000000000000003040204000000000000000104000406000000000000010406070a0b0000000000010104080a0b0000000000000004080a0c000800000000000408090a0907000000000004080606080400000000010304030304030100000001010000000001010000000000000000000000⟩
def a128 : Packed := ⟨(113,-502),.west,0x706050000000000000004060506000000000000010204000507000000000001020406080b0b0000000001030204090b0b0000000001010106090b0d00080000000001060a0b0b09070000000001050b0a07080400000000010407060404030100000001010101000001010000000000000000000000⟩
def a192 : Packed := ⟨(115,-502),.west,0x706050000000000010205060506000000000003050304000507000000000304020406080b0b00000001030402050a0b0b00000001030302070a0b0d00080001010103070a0b0b09070000000103070c0a07080400000001030508070404030100000103020203010001010000010101010101000000⟩
def a236 : Packed := ⟨(111,-504),.east,0x706050000000000010205060506000000000003050304000507000000000304020406080b0b00000001040603050a0b0b00000001040504070a0b0d00080001010204070a0b0b09070000000205080c0a07090400000002050709080605030100000205050405030001010000010303020201000000⟩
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
end TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRRL
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRRL.blank_if_entry
