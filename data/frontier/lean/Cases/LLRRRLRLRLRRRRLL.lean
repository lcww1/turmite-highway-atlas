import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRLRLRRRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-692,-1869,11,11⟩,0x103707e3787f37bff7ffdffbfe7f8,⟨[.left,.left,.right,.right,.right,.left,.right,.left,.right,.left,.right,.right,.right,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 7379144975
def period : Nat := 244

def a0 : Packed := ⟨(-690,-1859),.east,0x800000000000000000008030500000000000002060f040e0000000000000700010e000000000001040d030d09000000000003090d0d000b090800000105090808000a08040000020606060604020100000002030303030200000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-686,-1865),.west,0x9000000000000000000080406000000000000020610060f00000000000007000310000000000001040d030e0a000000000003090d0d000c0b09000103080b0908000b0a050001050908070605040200000104040404040402010000010101010101010100000000000000000000000000⟩
def a128 : Packed := ⟨(-684,-1869),.east,0x9000000000000000000080406000000000000020610060f00000000000007000310000000000001050e030e0a0000000000030b0f0d000c0b09000103080d0a08000b0a050102060a0a0a0705040200010407070707060402010001040405050302010100000101010202020000000000⟩
def a192 : Packed := ⟨(-686,-1865),.west,0x9000000000000000000080406000000000000020610060f00000000000007000310000000000001050e030e0a0000000000030b0f0d000c0b090001040a0d0a08000d0c050103090d0b0c0b0908040001050908080a0a0804010002060606060402010100000203030303020000000000⟩
def a244 : Packed := ⟨(-688,-1861),.east,0x9000000000000010100090506000000000001040813070f00000000000008030510000000000002060f040e0a00000000000710110e000c0b090001040d130d09000d0c050103090d0d0e0b0908040001050908080a0a0804010002060606060402010100000203030303020000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a244 52 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a244 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a244 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRLRLRRRRLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRLRLRRRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRLRLRRRRLL.blank_if_entry
