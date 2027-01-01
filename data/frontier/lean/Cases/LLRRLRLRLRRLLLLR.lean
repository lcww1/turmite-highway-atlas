import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLRRLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2955,-992,9,13⟩,0xc3e3f3f9fcff7ffffffffffffffe,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.right,.left,.left,.left,.left,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 78842701024
def period : Nat := 288

def a0 : Packed := ⟨(2958,-980),.south,0x50600000000000105070800000000000204070c00000000020404070c00000000020506090d00000000010406090c0d00000001020507090b0b000000010205070808000000000102050606000000000001020404000000000000010101000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(2958,-988),.north,0x60700000000000105080900000000000204080d00000000020405090d000000000205080c0e000000000205090d0e0e0000000204070a0c0c0b000000020306090908000000000204070706000000000104050504000000000101020201000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(2962,-982),.north,0x60700000000000105080900000000000204080d00000001030405090d000000010305080c0e000000010305090d0e0e0000010406090c0d0d0c0001020507090b0b09000001020507080807000000010205060605000000000102040402000000000001010101000000000000000000⟩
def a192 : Packed := ⟨(2960,-988),.south,0x60700000000000105080900000001010204080d00000001040505090d000000010306090c0e0000000103060b0e0e0e00000205090d0e0e0d0c000204080b0c0c0b0900000203070a090807000000020508070605000000010405050402000000010102020101000000000000000000⟩
def a256 : Packed := ⟨(2962,-984),.north,0x60700000000000105080900000001010204080d00000001040505090d000000010306090c0e0000020404060b0e0e0e00020506090d0e0e0d0c010406090c0d0d0c0901020507090b0b0907000102050708080705000001020506060502000000010204040201000000000101010100⟩
def a288 : Packed := ⟨(2960,-982),.south,0x60700000000010306080900000001020506090e000000010507080c0e0000000204070c0e0e0000020404070c0e0e0e00020506090d0e0e0d0c010406090c0d0d0c0901020507090b0b0907000102050708080705000001020506060502000000010204040201000000000101010100⟩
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
end TurmiteLean.Highways.Frontier.LLRRLRLRLRRLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRRLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLRRLLLLR.blank_if_entry
