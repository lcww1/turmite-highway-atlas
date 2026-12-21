import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨608,-1030,10,11⟩,0x1c07b3ecff3fcff3ffffffeffffb,⟨[.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.left,.right,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 4282079902
def period : Nat := 236

def a0 : Packed := ⟨(611,-1021),.south,0x400000000000000000102040004060000000001020400070a0000000001030204080a0000000001010105080a0000000000000105080a00000000000001050a08060800000000010407050304000000000101010100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(615,-1021),.north,0x400000000000000000102040005070000000102020400080b00000001020302050a0b00000001030202070a0b00000001010103070a0b00000000000103070c0a070800000001030508070404000000010302020301000000000101010101010000000000000000000000⟩
def a128 : Packed := ⟨(609,-1027),.south,0x1020500000000000000030503040005070000000304020400080b00000001040603050a0b00000001040504070a0b00000001010204070a0b00000000000205080c0a080900000002050709080605000000020505040503000000000103030202010000000000000000000000⟩
def a192 : Packed := ⟨(611,-1027),.south,0x1020500000000000000030503040005070000000304020400080b00000001040604060a0b000000010406070a0b0b000000010104080a0b0b000000000004080a0d0a08090000000408090a090705000000040806060804000000010304030304030100000101000000000101⟩
def a236 : Packed := ⟨(613,-1023),.south,0x1020500000000000000030706050005070000000406050600080b00000102040604060a0b000001020406070a0b0b000001030204080a0b0b000001010105080a0d0a080900000105080a0b090705000001050a08060804000000010407050304030100000101010100000101⟩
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
end TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRLR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLLRRRLLLRLR.blank_if_entry
