import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLLRLLRLRRLLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-2266,-2718,10,11⟩,0x7e3f8ff0fc3f1fdff7fdfffff7f,⟨[.left,.left,.left,.right,.left,.left,.right,.left,.left,.right,.left,.right,.right,.left,.left,.left],by decide⟩,(-2,-2)⟩
def clock : Nat := 90021424308
def period : Nat := 292

def a0 : Packed := ⟨(-2262,-2708),.south,0xe0c0600000000000002080d070403000000000702080b080400000000000002050804000000000000060104030000000000060904000000000000090104030000000000080a04000000000000000003030000000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(-2264,-2712),.north,0xf0e0a030303000000030b110b08080300000008040a0d0b0600000000000002060a05000000000000060104050200000000060904000202000000090104030000000000080a04000000000000000003030000000000000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(-2258,-2716),.north,0xf0e0a030303000000030b110b08080300000008040a0d0b0600000000000002070c06000000000000070206080300000000070c060003030000010b0206080300000000090c05000303000000000105070300000000000002020303000000000000000000000000000000⟩
def a192 : Packed := ⟨(-2264,-2716),.south,0xf0e0a030303000000030b110b08080300000008040a0d0b0600000000000002070c060303000000000702070a0703000000070c070205070300010b02060a05000303000a0d05010406030000000408080400020200000003040403000000000000000000000000000000⟩
def a256 : Packed := ⟨(-2260,-2716),.south,0xf0e0a030303000000030b110b08080300000008040a0d0b0600000000000002070c060303000000000702070a0703000000070c070205070300010b03080c06000303000a0f0903060803000000060c0c0600030300000308060608030000000003030000030300000000⟩
def a292 : Packed := ⟨(-2264,-2710),.south,0xf0e0a030303000000030b110b09090300000008040a0e0c0600000000000002080d070403000000000702080b0804000000070c070205080400010b03080c06010403000a0f0a04060904000000060d10090104030000030807080a040000000003030000030300000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a292 36 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a292 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a292 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLLRLLRLRRLLL
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLRLRRLLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLLRLLRLRRLLL.blank_if_entry
