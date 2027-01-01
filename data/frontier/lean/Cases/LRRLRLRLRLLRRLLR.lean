import Propagation

namespace TurmiteLean.Highways.Frontier.LRRLRLRLRLLRRLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨3665,554,11,11⟩,0x1ff3fe7feffffdffe7f8fe1fd1fe018,⟨[.left,.right,.right,.left,.right,.left,.right,.left,.right,.left,.left,.right,.right,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 67663160021
def period : Nat := 228

def a0 : Packed := ⟨(3667,556),.east,0x101010100000100000000010302020404030100000001020404000703020000010405060604050000000002050808040500000000000204050808000000000000020405080c00060000000002050707080c0a0000000000000000090d000000⟩
def a64 : Packed := ⟨(3673,560),.east,0x101010100000100000000010302020404030100010102020404000703020001030506080704050000000103050a0c060500000000010304070c0a0000000000000407090d0e00070000000003080a0a0a0d0b00000000000000000a0e000000⟩
def a128 : Packed := ⟨(3675,560),.east,0x101010303010000000000010404040502000100010202050602030504030101040404030404000703020103040506080704050000010304050a0c060500000001030404070c0a0000000001010407090d0e00070000000003080a0a0a0d0b00000000000000000a0e000000⟩
def a192 : Packed := ⟨(3669,562),.west,0x101010100000000000000010302020403010000000001020404050502000100010405060602030504030102050808040404000703020204050808080704050000020405080c0c060500000002050707080c0a0000000001040707090d0e00070000000104080a0a0a0d0b00000000000000000a0e000000⟩
def a228 : Packed := ⟨(3669,558),.east,0x101010100000101000000010302020404030100000001020404060703020200010405060604050507070202050808040505000906030204050808080705060000020405080c0c060600000002050707080c0a0000000001040707090d0e00070000000104080a0a0a0d0b00000000000000000a0e000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a228 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a228 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a228 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRRLRLRLRLLRRLLR
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRLRLLRRLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRRLRLRLRLLRRLLR.blank_if_entry
