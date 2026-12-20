import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLLLLRLLLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-20,-331,10,9⟩,0x380f93ffffff7fcff3fc7f,⟨[.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.left,.left,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 112965503
def period : Nat := 524

def a0 : Packed := ⟨(-12,-325),.west,0x40902000000000000000c0d05010000000e0000010405010000020d0d0b0c0102010000030f07050d030100000000020a0a020100000000000001010100000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-14,-329),.east,0x40902000000000000000c0d05010000000f0000020506020000030e0d0b0d090a020000041008060e0b0901000000030b0c050201010000000001020401000000000000000001010000000000000000000000000000⟩
def a128 : Packed := ⟨(-16,-327),.west,0x40902000000000000000c0d05010000000f0000020506020000030e0d0c0e090a0200000410080717120901000000030b12120a02010000000002090902010000000000010101010000000000000000000000000000⟩
def a192 : Packed := ⟨(-16,-327),.east,0x40902000000000000000c120a020100000f0000020b10070100030e0d0c0e0d120701000410080717160d02010000030b12120b03010000000002090902010000000000010101010000000000000000000000000000⟩
def a256 : Packed := ⟨(-12,-327),.east,0x40902000000000000000c120a020100000f0000020b11080100030f0e0e10111708010004110c0c1d1e1102010000030e16170f030100000000020a0a02010000000000010101010000000000000000000000000000⟩
def a320 : Packed := ⟨(-16,-331),.east,0x40902000000000000000c120a020100000f0000020b1108010003100f0e10121809020004130d0c1d1f190a020000040f1718100b0901000000030b0c05020101000000010102030100000000000000000001000000⟩
def a384 : Packed := ⟨(-16,-329),.east,0x40902000000000000000c120a020100000f0000020b1108010003100f0e10121809020004130d0c1e20190a020000040f171918120901000000030b12110a0201000000010209090201000000000001010101000000⟩
def a448 : Packed := ⟨(-16,-325),.west,0xa100300000000000000141b0b020100000f0000040e1409020103100f0e10131b0c040104130d0c1e201a0c040100040f171919130902010000030b12120a0201000000010209090201000000000001010101000000⟩
def a512 : Packed := ⟨(-14,-329),.east,0xa100300000000000000141b0b020100000f0000040f1409020103100f0e10141c0d050104130d0c1e202114050100040f1a1d1b1c1102010000030e17150d030100000001020a0a0201000000000001010101000000⟩
def a524 : Packed := ⟨(-14,-327),.west,0xa100300000000000000141b0b020100000f0000040f1409020103100f0e10141c0d05010413100e1e20211405010004121d1d1b1c1102010000030f17150d030100000001020a0a0201000000000001010101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a448 64 := Zone.leg (by decide +kernel)
theorem part448 : band.Leg a448 a512 64 := Zone.leg (by decide +kernel)
theorem part512 : band.Leg a512 a524 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a524 period :=
  (Zone.Leg.append (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192)) (Zone.Leg.append (Zone.Leg.append part256 part320) (Zone.Leg.append part384 (Zone.Leg.append part448 part512))))
theorem closes : band.checked a0 a524 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLLLLLLRLLLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLLRLLLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLLLRLLLLL.blank_if_entry
