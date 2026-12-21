import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRRLLLRLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨768,1158,9,13⟩,0x1f8fe7f3f9fcfe7fbffffff3f0e020,⟨[.left,.left,.left,.left,.right,.right,.right,.left,.left,.left,.right,.left,.left,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 1896286969
def period : Nat := 344

def a0 : Packed := ⟨(773,1158),.east,0x1010100000000000001060700000000000003090c00000000000003070c00000000010101050d01000000010607060b0e0f000002080c0907090100000205080c0c0b0000000002060e030000000000000500000000000000000000000000⟩
def a64 : Packed := ⟨(775,1162),.east,0x1010100000000000001060700000000000003090c00000001010104070c00000001060602050d01000001060b08060b0e0f0001050b0f0a0709010000040a0c0d0c0b0000000106090e030000000001020600000000000000010000000000⟩
def a128 : Packed := ⟨(771,1166),.west,0x30301000000000001050907000001010102080c0c00000106060408090c000001060b0803050d01000103070b08060b0e0f0002050b0f0a0709010000040a0c0d0c0b0000000106090e030000000001020600000000000000010000000000⟩
def a192 : Packed := ⟨(771,1168),.east,0x1010101000000000001060603020000000001060b0703000000000103090d080000010101030a0f0d000001060604090a0c000001060b0803050d01000103070b08060b0e0f0002050b0f0a0709010000040a0c0d0c0b0000000106090e030000000001020600000000000000010000000000⟩
def a256 : Packed := ⟨(771,1164),.west,0x1010101000000000001060705030000000002080c09040000000002050a0d080000010101030b100d000001060604090b0d000001060b0804051004000103070b09070e14120002050b0f0c0b0e040000040a0c0f100d0000000106090f040000000001020600000000000000010000000000⟩
def a320 : Packed := ⟨(771,1162),.west,0x1010101000000000001060705030000000003090c09040000000003070c0e080000010101050d110e0000010607060b0e0f000002080c0907091104000205080b0a080e14120002060c100c0b0e040000040c0e0f100d000000030a0b0f040000000003050700000000000000010000000000⟩
def a344 : Packed := ⟨(775,1160),.east,0x1010101000000000001060705030000000003090c09040000000003070c0e080000010101050d110e0000010607060b0e0f000002080c0907091104000205080c0c0b1014120002060e13100d0e040000050d0f10100d000000040a0b0f040000000003050700000000000000010000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a344 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a344 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a344 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRRLLLRLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLLLRLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRRLLLRLLRLL.blank_if_entry
