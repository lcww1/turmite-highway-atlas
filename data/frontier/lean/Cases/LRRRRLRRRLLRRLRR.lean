import Propagation

namespace TurmiteLean.Highways.Frontier.LRRRRLRRRLLRRLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨441,-237,11,10⟩,0x607e8ef1fe3ff7fffffffbffffb,⟨[.left,.right,.right,.right,.right,.left,.right,.right,.right,.left,.left,.right,.right,.left,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 362416979
def period : Nat := 288

def a0 : Packed := ⟨(444,-229),.east,0x9050000000000000000050804050008000000000001000705060a000000000001030406080a00000000000101040808090a0b000000000004080806060a0c0000000001040402020506000000000000000000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(448,-233),.east,0xa060000000000000000060905060009000000000102000907070b000000000102050707090b000000000103040608090b0b0b000001010207080907070b0c0000000204050503030606000000010101010101000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(450,-229),.west,0xa060000000000000100060905060009000000010202000907070b000000010202050707090b000000010203040608090b0b0b000103020408080909090b0c0101010506060808060606000001030303050503010000000101010101010101000000000000000000000000⟩
def a192 : Packed := ⟨(448,-235),.east,0xa060000000000000104090905060009000000050905000907070b000000050804050707090b000000010507050608090b0b0b000103040608080909090b0c0101040806060808060606000004070503050503010000000103030101010101000000000000000000000000⟩
def a256 : Packed := ⟨(446,-233),.east,0xa060000000000000104090905060009000000050905000907080c0000000508040507080b0c0000000105070506090b0c0c0c000103040608080a0a0b0d0d01010408080808080a0b07000004080806060809050000000104040202040401000000000000000000000000⟩
def a288 : Packed := ⟨(446,-231),.east,0xa060000000000000104090905060009000000050905000907080c0000000508040507080c0c00000001050705060a0c0c0c0c0001030406080a0c0c0c0d0d0101040808090a0b0c0b07000004080806060a0c060000000104040202050603010000000000000000000101⟩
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
end TurmiteLean.Highways.Frontier.LRRRRLRRRLLRRLRR
#print axioms TurmiteLean.Highways.Frontier.LRRRRLRRRLLRRLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRRRLRRRLLRRLRR.blank_if_entry
