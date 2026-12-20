import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨554,-260,8,9⟩,0xf8fcfefefeffffffff,⟨[.left,.left,.right,.right,.left,.right,.right,.left,.right,.left,.right,.left,.left,.left,.right,.right],by decide⟩,(2,0)⟩
def clock : Nat := 830769693
def period : Nat := 148

def a0 : Packed := ⟨(555,-256),.east,0x10102040000000001040507090000000104070a0e000000010206080b000000000103050809000000000103060700000000000102040000000000000101⟩
def a64 : Packed := ⟨(557,-252),.west,0x20100000000000203040500000002040607080900000205080a0c0f0000010405080a0d00000101020405090a000000000204070800000000000204050000000000000202⟩
def a128 : Packed := ⟨(561,-256),.east,0x202000000000002040505000000020407090a0a00000306090e111100000205070b0e0f000001020407080a0a000001020507080800000001020405050000000001010202⟩
def a148 : Packed := ⟨(557,-256),.east,0x202000000010102040505000001040507090a0a000104070a0e111100010206080b0f0f000001030508090a0a000001030607080800000001020405050000000001010202⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a148 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a148 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a148 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLLRR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRLRLRLLLRR.blank_if_entry
