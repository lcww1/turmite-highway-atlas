import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRLRRLLRLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-471,-96,8,9⟩,0xf1f3f7ffefcf8f060,⟨[.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.left,.right,.left,.left,.left,.left],by decide⟩,(-2,2)⟩
def clock : Nat := 612038749
def period : Nat := 236

def a0 : Packed := ⟨(-465,-96),.west,0x202020200000002050c0b02000003070f040b0200000b05090d040200000a0f01050200000003040602000000000008020000000000⟩
def a64 : Packed := ⟨(-469,-92),.east,0x20202020000000204090902000002050d10080200030710060c0302000b050a0f050200000b100206020000000407080200000000000a030000000000⟩
def a128 : Packed := ⟨(-469,-92),.west,0x202020200000002050c0b02000002060f140b02000309150a0e0402000c0a1113060200000c1407080200000004080a0300000000000a030000000000⟩
def a192 : Packed := ⟨(-467,-90),.east,0x202020200000002050c0b02000002050e130b0200020610160c04020309150b0f0502000c0a1113060200000c1407080200000004080a0300000000000a030000000000⟩
def a236 : Packed := ⟨(-467,-94),.west,0x202020200000002050c0b02000003070f140b0200040b15190d0402040d1a0f110502000d0c1314060200000c1408080200000004080a0300000000000a030000000000⟩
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
end TurmiteLean.Highways.Frontier.LLLLRRLRRLLRLLLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRRLLRLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRRLLRLLLL.blank_if_entry
