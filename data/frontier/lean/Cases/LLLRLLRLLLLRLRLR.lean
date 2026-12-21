import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLLLLRLRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨226,-971,12,9⟩,0xf01ff3ffffffeffeffeffcff8,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.left,.left,.left,.right,.left,.right,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 2278603114
def period : Nat := 332

def a0 : Packed := ⟨(227,-963),.south,0xa0c0d0400000000000000080a0d02040000040700000808080d01020000030607070707090c0f0e0000030704040607090b0c00000003030101030404050500000000000000000000010100000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(231,-969),.south,0xa0c0f0600000000000000080a0d040600000407000008080a11040300000306070707070b10120f00000307040406070b0f0e000000030301020507090a0700000000000001010303020200000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(229,-967),.north,0xa0c0f0600000000000000080a0d040600000508000008080a11040300010407080808070b10120f00010407070707080b0f0e0000030704040607090b0c0800000303010103040405050300000000000000000001010000000000000000000000000000⟩
def a192 : Packed := ⟨(229,-969),.south,0xb0d0f06000000000000000a0c0f0606000005080000080a0d140603000104070808080a1114130f000104070707070b10120f00000307040406070b0f0e0800000303010103040609070300000000000000000002020000000000000000000000000000⟩
def a256 : Packed := ⟨(235,-967),.south,0xb0d0f06000000000000000a0c0f0606000005080000080a0d140603000205070808080a1114130f030404070707070b10120f00030607060606070b0f0e080003070404060607090a070300030301010303030302020000000000000000000000000000⟩
def a320 : Packed := ⟨(229,-967),.south,0xb0d0f06000000000000000a0c0f0606030407090000080a0d140603040909080808080b1214130f040707080808080c10120f00030607070707090c0f0e0800030704040607090b0c080300030301010304040505030000000000000000000101000000⟩
def a332 : Packed := ⟨(229,-965),.south,0xb0d0f06000000000000000b0d0f06060304070900000a0c0d1406030409090808080a0d1214130f040707080808080d11120f00030607070707090c0f0e0800030704040607090b0c080300030301010304040505030000000000000000000101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a332 12 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a332 period :=
  (Zone.Leg.append (Zone.Leg.append part0 (Zone.Leg.append part64 part128)) (Zone.Leg.append part192 (Zone.Leg.append part256 part320)))
theorem closes : band.checked a0 a332 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLLLLRLRLR
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLLRLRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLLLRLRLR.blank_if_entry
