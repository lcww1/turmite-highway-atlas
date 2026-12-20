import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRRLLLRLLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-260,-390,12,9⟩,0x700700fe0ffc7fe7ff3ff3ff3ff,⟨[.left,.right,.right,.left,.right,.right,.left,.left,.left,.right,.left,.left,.right,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 143589773
def period : Nat := 184

def a0 : Packed := ⟨(-249,-384),.west,0x80c02000000000000000000060a0c00000000000000000707050508000e00000000000505030204080d0a03000000000306050303050804000000000304040202030303010000000000000101010101010000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-257,-386),.west,0x90e03000000000000000000070d0e0000000000000000080806080c020f0000000000060604060a0c100c04010000000307070505070b06010000000304040202030404010000000000000101010101010000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-259,-386),.west,0x90e03000000000000000000070d0e0000000000000000080806080c020f0000000000060604060a0c110e05010000000307070505080f0c04000000030405030204070a050000000000020504030303030100000000010303010101010100000000000000000000000000⟩
def a184 : Packed := ⟨(-251,-386),.west,0x90e03000000000000000000070d0e0000000000000000080806080c020f0000000000060604060a0c110e0501000000040707050508100e05010000040505030204080d0a0300000001030605030305080400000001030404020203030301000001010000010101010101⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a184 56 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a184 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a184 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRRLLLRLLRLLL
#print axioms TurmiteLean.Highways.Frontier.LRRLRRLLLRLLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRRLLLRLLRLLL.blank_if_entry
