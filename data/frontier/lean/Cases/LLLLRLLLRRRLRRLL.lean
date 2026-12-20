import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRLLLRRRLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-499,153,10,7⟩,0x304ffffffdff3fcff,⟨[.left,.left,.left,.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 134149241
def period : Nat := 240

def a0 : Packed := ⟨(-491,158),.west,0xa0900000000000100000b0a05010000080e0f0b08090501000004090b0b050509040000000404040101040400000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-497,156),.west,0xb0a00000000000200000d0c050100000911110c090a06010000050c0e0f0b080a0400000005050a0a04040400000000000303000000000000000000000000000000⟩
def a128 : Packed := ⟨(-495,154),.west,0xb0a00000000000200000d0c070300000911110c090a09080400050c10110b080b0a04000005070d0c05050904000000000405010104040000000000000000000000⟩
def a192 : Packed := ⟨(-499,156),.west,0xb0a00000000000200000d0c080404040911110c0a0c0a090904050c10110d0a0b0a05000005070d0f0b08090400000000040a0a0404040000000000030300000000⟩
def a240 : Packed := ⟨(-493,156),.west,0xb0a00000000000200000d0c080404040911110c0a0c0a090904050c11110d0a0b0a05010005080e0f0b08090501000004090b0b0505090400000404040401010404⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a240 48 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a240 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a240 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRLLLRRRLRRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLLRRRLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRLLLRRRLRRLL.blank_if_entry
