import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRLLRRRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-818,1406,11,10⟩,0x7f9ff7ffffdff87f0fe0fc0f00c,⟨[.left,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right,.right,.left,.left,.left,.right],by decide⟩,(-1,1)⟩
def clock : Nat := 12582127156
def period : Nat := 122

def a0 : Packed := ⟨(-808,1412),.north,0x1010101000000000000010205050201000000000102060808060201000004060a0a090a09060100000000000c0b0a0b060100000000000d0b0c0803010000000000000d090402000000000000000005030000000000000000000001000000⟩
def a64 : Packed := ⟨(-814,1414),.south,0x101000000000000000001020403000000000000010206080603000001010204090a09080402000005070c0d0b0b09070200000000000d0c0a0b070200000000000e0c0c0804020000000000000e0a0503000000000000000006050100000000000000000002010000⟩
def a122 : Packed := ⟨(-809,1413),.north,0x1010101000000000000010205050201000000000102060808060201010204060a0a090a0906010005090e0e0c0b0a0b0601000000000d0d0b0c080301000000000e0c0d0904020000000000000e0a0503000000000000000006050100000000000000000002010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a122 58 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a122 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a122 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLRLLRRRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRRRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRLLRRRLLLR.blank_if_entry
