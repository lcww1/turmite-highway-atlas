import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLLRLLLRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨342,326,12,6⟩,0xffffffffffff1fe002,⟨[.left,.left,.right,.right,.right,.left,.left,.left,.right,.left,.left,.left,.right,.left,.left,.right],by decide⟩,(0,2)⟩
def clock : Nat := 241332189
def period : Nat := 196

def a0 : Packed := ⟨(343,326),.east,0x101020201010101020200000104060807080806050302000000000a0a0b090909060400000000000000000000000500⟩
def a64 : Packed := ⟨(351,328),.east,0x1010101010101010101000102040404040203050503010104070a0a0b0907070705010000000b0b0c0a0909080600000000000000000000000600⟩
def a128 : Packed := ⟨(347,330),.east,0x10101010101010100000001020404040405040201000103060606060508090603010105090a0a0b0a0a0a0805010000000b0b0c0a0a0a080600000000000000000000000600⟩
def a192 : Packed := ⟨(343,330),.west,0x1010202010101010202000001040608070808060503010002060a0a0a0b09090906030102060a0b0b0c0a0a0a0805010000000b0b0c0a0a0a080600000000000000000000000600⟩
def a196 : Packed := ⟨(343,328),.east,0x1010202010101010202000001040608070808060503020002060a0a0a0b09090906040202060a0b0b0c0a0a0a0805020000000b0b0c0a0a0a080600000000000000000000000600⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a196 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a196 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a196 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLLLRLLLRLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLRLLLRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLLRLLLRLLR.blank_if_entry
