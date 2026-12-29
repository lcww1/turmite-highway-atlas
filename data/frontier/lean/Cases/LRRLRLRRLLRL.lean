import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRRLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨470,-1394,9,10⟩,0xfe7f3f9fdffffdfbfdfeff,⟨[.left,.right,.right,.left,.right,.left,.right,.right,.left,.left,.right,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 5181549495
def period : Nat := 236

def a0 : Packed := ⟨(476,-1385),.west,0x50b0805000000000007050b0500000000000a000207010000000007090b07010000000306070403010000030204040403010000050400030303010000000301010101010000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(476,-1389),.west,0x60b0805000000000008060b0501010000000b0103090301000000080b0d090301000004070a0604030100040305050605020100060500030404020100000402020202030100000001010101010100000000000000000000⟩
def a128 : Packed := ⟨(472,-1389),.west,0x60c0905000000000009080c0501010000000c03050b0401000000090d110e0501000004080c0808080300040305060708070300060500030607030100000402020303030100000001010101010100000000000000000000⟩
def a192 : Packed := ⟨(472,-1385),.west,0x60c0906000000000009080c0602010000000c03050b0603000000090d110e0703000004080c08080a0501040305060708090601060500030607040301000503020404040301000205040303030301000103030101010101⟩
def a236 : Packed := ⟨(474,-1387),.west,0x60c0906010101000009080c0603030100000c04050b08050000000a0f13110b05000004090d0a0c0e07010403050607090b0701060500030607040301000503020404040301000205040303030301000103030101010101⟩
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
end TurmiteLean.Highways.Frontier.LRRLRLRRLLRL
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRRLLRL.blank_if_entry
