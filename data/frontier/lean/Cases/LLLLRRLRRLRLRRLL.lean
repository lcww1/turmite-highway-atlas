import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLRRLRRLRLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-409,-1865,6,6⟩,0x63efff7cf,⟨[.left,.left,.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.right,.right,.left,.left],by decide⟩,(-1,-1)⟩
def clock : Nat := 61706516606
def period : Nat := 114

def a0 : Packed := ⟨(-407,-1861),.south,0xa0a0000000700040602000802080d020002060d0d0400000202040400000000000000⟩
def a64 : Packed := ⟨(-405,-1861),.south,0xb0b00000007020909020008040c10050202060d120b020002040a0a02000002020202⟩
def a114 : Packed := ⟨(-408,-1862),.south,0xb0b00000008040a0a03000a0710140602030812180d020002060d0d04000002020404⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a114 50 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a114 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a114 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLRRLRRLRLRRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRRLRLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLRRLRRLRLRRLL.blank_if_entry
