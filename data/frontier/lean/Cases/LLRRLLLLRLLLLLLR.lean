import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLLLLRLLLLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨55,537,11,11⟩,0x1f83f87f8ff9ffbffbff3fe1fc36018,⟨[.left,.left,.right,.right,.left,.left,.left,.left,.right,.left,.left,.left,.left,.left,.left,.right],by decide⟩,(2,2)⟩
def clock : Nat := 836588158
def period : Nat := 228

def a0 : Packed := ⟨(59,537),.north,0x101010100000000000000010808020100000000000001090f080201000000000001030b010a03010000000000010700030c0401010000000105080f090107050000000001020a070b030c000000000001000a0300000000000000000103000000⟩
def a64 : Packed := ⟨(61,545),.south,0x101010100000000000000010403010100000000000001040a080201000000000001020a10090301000000000001030c020b04010101000000010700030d0906020000000105080f0a070d060000000001020a080d050d000000000001000b0400000000000000000204000000⟩
def a128 : Packed := ⟨(61,543),.south,0x101010100000000000000010808020100000000000001090f090301000000000001030b110b0401000000000001050f081004010101000000020a07080d09060200000001060a100a070d060000000001020a080d050d000000000001000b0400000000000000000204000000⟩
def a192 : Packed := ⟨(61,543),.south,0x101010100000000000000010808020100000000000001090f080201000000000001030b110a03010000000000010710120b0401000000000105080f081004010101000101020a07080d09060200000001060a100a070d060000000001020a080d050d000000000001000b0400000000000000000204000000⟩
def a228 : Packed := ⟨(61,539),.north,0x101010100000000000000010808020100000000000001090f080201000000000001030b110a03010000000000010710130c0401010100000105080f091107050201000101020a070b130c060200000001060a130d070d060000000001030b080d050d000000000102000b0400000000000000000204000000⟩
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
end TurmiteLean.Highways.Frontier.LLRRLLLLRLLLLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLRLLLLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLLLLRLLLLLLR.blank_if_entry
