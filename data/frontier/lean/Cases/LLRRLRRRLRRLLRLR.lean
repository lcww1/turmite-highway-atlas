import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRRRLRRLLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨802,511,8,9⟩,0xfcfffffefefefefef8,⟨[.left,.left,.right,.right,.left,.right,.right,.right,.left,.right,.right,.left,.left,.right,.left,.right],by decide⟩,(2,0)⟩
def clock : Nat := 2560026921
def period : Nat := 172

def a0 : Packed := ⟨(803,514),.east,0x2040500000101020407090000010406080d0000000205090b0d0000000205090b0d000000010406080b0000000101020405000000000000000000⟩
def a64 : Packed := ⟨(809,512),.east,0x10102040500000102040507090001020508090d00000104060a0c0d00000206070b0e0f0000030507090b0d0000010204050505000000000202000000⟩
def a128 : Packed := ⟨(807,514),.east,0x101000000000001020406060000010205080a0a000104070b0e0f000102070a0c0f0f00010407090c0f1000010405070a0d0e0001010204050606000000000202000000⟩
def a172 : Packed := ⟨(805,514),.east,0x202000000000002040506060101020407090a0a010406080d0f0f000205090b0d0f0f000205090b0d101000010406080b0e0e0001010204050606000000000202000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a172 44 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a172 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a172 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRRRLRRLLRLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRRLLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRRRLRRLLRLR.blank_if_entry
