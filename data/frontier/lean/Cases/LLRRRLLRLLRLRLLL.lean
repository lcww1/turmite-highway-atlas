import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLLRLLRLRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨212,-343,8,10⟩,0x20307fffffffffffffff,⟨[.left,.left,.right,.right,.right,.left,.left,.right,.left,.left,.right,.left,.right,.left,.left,.left],by decide⟩,(0,-4)⟩
def clock : Nat := 153118005
def period : Nat := 288

def a0 : Packed := ⟨(217,-334),.west,0xb000000000000000a080000000000050809090906020002060a0a050100000104050504010000010101010101000000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(213,-340),.west,0xc000000000000000c0a000000000005090b0a0a07020002060a0b080502000104060608080300010102040607030000000002030202000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(215,-340),.west,0xc000000000000000c0a000000000005090b0b0c09030002070c0c0b09030002080a070b0c0400020404050b0c040000000103060502000000010100000000000000000000000000000000000000⟩
def a192 : Packed := ⟨(217,-340),.east,0xc000000000000000c0a0000000000060a0c0c0c09030103080d0d0c09030103080a080c0c0401040505070c0c040101010508080502000002070803000000000203030200000000000000000000⟩
def a256 : Packed := ⟨(217,-338),.east,0xc000000000000000c0a0000000000060a0c0c0c09030103090e0d0c09030103090c080c0c0402060908070c0c0402050809090906020002060a0a05010000010405050401000001010101010100⟩
def a288 : Packed := ⟨(217,-338),.west,0xc000000000000000c0a0000000000070c0d0d0d090302050c110f0d090302050b0e0a0d0c0402070a08080d0c0402050809090906020002060a0a05010000010405050401000001010101010100⟩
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
end TurmiteLean.Highways.Frontier.LLRRRLLRLLRLRLLL
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLRLRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLLRLLRLRLLL.blank_if_entry
