import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLLRRRLRRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-337,-988,12,7⟩,0x13f3ff7ff7ffffffff3ff,⟨[.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.left,.right,.right],by decide⟩,(-2,-2)⟩
def clock : Nat := 1986504881
def period : Nat := 288

def a0 : Packed := ⟨(-329,-982),.west,0xc00000d060300000000000f0b080c0d08030000000007090806080c0904010000000405050504040503010000000101010100000101000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-331,-986),.west,0xd00000d06030000000000100d090d0e080300000000070a0c0b0b0d0904010000000405080b08050503010000010303030503010101000000010202030301000000000000000000010100000000000000⟩
def a128 : Packed := ⟨(-335,-984),.west,0xd00000d06040100000000100d090d100d0803010000070a0c0b0b10110b030100000405080b09060807020000010303030505020103020000010202030303020001010000000000010101010000000000⟩
def a192 : Packed := ⟨(-335,-986),.west,0xd00000d06050302010000100d090d100d0906040100070a0c0b0b10110b060300000405080b0906090a070300010303030505030408070401010202030303030203040301000000010101010000010100⟩
def a256 : Packed := ⟨(-333,-986),.east,0xd00000e09070302010000100d090d12130d06040100070a0c0c0c12150d060300000405090d0b080c0d08030001030304070705070c090401010202030404040304050301000000010101010000010100⟩
def a288 : Packed := ⟨(-331,-984),.west,0xd00000e09070302010000100d090d12130d06040100080c0d0d0c12150d0603000006080c0f0b080c0d08030001040507090806080c090401010203040505050404050301000000010101010000010100⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a288 32 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a288 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a288 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLLLRRRLRRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LRLLLRRRLRRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLLRRRLRRLLLRR.blank_if_entry
