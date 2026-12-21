import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRLLLRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨770,-602,10,8⟩,0xc0382ffbfefffffffbfc,⟨[.left,.left,.left,.right,.right,.left,.right,.left,.left,.left,.right,.left,.left,.left,.right,.right],by decide⟩,(1,-1)⟩
def clock : Nat := 3645721681
def period : Nat := 138

def a0 : Packed := ⟨(771,-596),.west,0x100000000000000000002070000000000010000020900000c0b0f0b0000030a0b08090d09050000030404060b09040301000000010606030200000000000101010100000000000000000000000000⟩
def a64 : Packed := ⟨(777,-596),.west,0x100000000000000000003070000000000020002050b01000c0c110c0002060c0c08090e0b060001050504060b09050502010101040907040301010000010505030200000000000101010100000000⟩
def a128 : Packed := ⟨(775,-598),.west,0x10200000000000000000105090000000000020002070e02000c0c110c00020910100a090e0b0600030a0b08090d09050502030404060b09040301010000010606030200000000000101010100000000⟩
def a138 : Packed := ⟨(772,-597),.west,0x10200000000000000000105090000000000020002070e02020e0d110c00020910100c0b0f0b0600030a0b08090d09050502030404060b09040301010000010606030200000000000101010100000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a138 10 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a138 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a138 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLRLLLRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLLRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLLRLLLRR.blank_if_entry
