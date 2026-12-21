import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLLRRRLLLLRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨102,700,11,10⟩,0x3f9ff3fffffffbfe7fe3ec0e00c,⟨[.left,.left,.left,.left,.right,.left,.left,.right,.right,.right,.left,.left,.left,.left,.right,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 1390708830
def period : Nat := 348

def a0 : Packed := ⟨(111,703),.north,0x404040400000000030302090f0c04000000000308060a030d0303030000000a01000b0a0a08030000000b09050b0e0f060000000000000101000d0500000000000000000005040000000000000000000000000000⟩
def a64 : Packed := ⟨(105,705),.south,0x3030101030300000000000308050508030000000404030a0f0c0501000000040b080a030d0303030000000c06030b0a0a08030000000c0d090c0e0f060000000000000202000d0500000000000000000005040000000000000000000000000000⟩
def a128 : Packed := ⟨(107,705),.south,0x3030101030300000000000308050508030000000404030a100d0602040400040b080a040f06080a0400000c06030b0c0d0c0a0400000c0d090c0e10070404000000000202000d0500000000000000000005040000000000000000000000000000⟩
def a192 : Packed := ⟨(105,707),.north,0x3030101030300000000000308050508030000000404030a100d0603050400040b080b061006080b0500000c06050e0d0e0d0b0500000c0d0c0f1013090504000000000404011108000000000000000000070a0400000000000000000004040000⟩
def a256 : Packed := ⟨(105,709),.north,0x404030300000000030302080c090300000000030806090f080100000404030a100e0805060400040b080b061006080b0500000c06050e0d0e0d0b0500000c0d0c0f1013090504000000000404011108000000000000000000070a0400000000000000000004040000⟩
def a320 : Packed := ⟨(103,705),.south,0x404040400000000030302090f0c04000000000308060a130d0303030404030a11100b08080803040b080b0813080a0c0500000c0605100f0e0e0c0500000c0d0c101113090504000000000404011108000000000000000000070a0400000000000000000004040000⟩
def a348 : Packed := ⟨(109,705),.north,0x404040400000000030302090f0c04000000000308060a130d0303030404030a11100b0a0a0803040b080b09150b0e0f0600000c0606111111100d0500000c0d0c101113090504000000000404011108000000000000000000070a0400000000000000000004040000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a348 28 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a348 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a348 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLLRRRLLLLRL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRRRLLLLRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLRRRLLLLRL.blank_if_entry
