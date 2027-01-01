import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRRLRRLLRRLLLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2269,1171,10,11⟩,0x3e0fc3f0ff3feffbfeffbffffff8,⟨[.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.right,.right,.left,.left,.left,.right],by decide⟩,(2,0)⟩
def clock : Nat := 39488686324
def period : Nat := 212

def a0 : Packed := ⟨(2272,1178),.south,0x10100000000000000010306090000000000000105070b0000000000000104060608090000000001040606060809000000010406060606080000000104060606060800000001040607070809000000010206070a0b0d0f000000010305070a0b0b00000000010102000000⟩
def a64 : Packed := ⟨(2276,1178),.north,0x10100000000000000010306090000000000000105070b000000000000010406070a0a0000000002050607080a0a000000020506060708090000000205060607080900000002050607080c0c000000020307090d0f10100000000205080a0b0c0c00000000020202000000⟩
def a128 : Packed := ⟨(2276,1174),.south,0x101000000000000000105090a00000000000102080c0d000000000001040608090a0a0000000104060608090a0a000001040606060809090000010406060608090900000103050608090c0c0000010404080a0d0f10100001020406080a0b0c0c00000101020202000000⟩
def a192 : Packed := ⟨(2276,1180),.north,0x101000000000001010206090a00000000010405090c0d000000000104060608090a0a0000010406060608090a0a000104060606060809090001040606060608090900010406070708090c0c00010206070a0b0d0f101000010305070a0b0b0c0c00000101020303000000⟩
def a212 : Packed := ⟨(2274,1178),.south,0x10102020000000000010306090a0a000000000105070b0d0d000000000104060608090a0a0000010406060608090a0a000104060606060809090001040606060608090900010406070708090c0c00010206070a0b0d0f101000010305070a0b0b0c0c00000101020303000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a212 20 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a212 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a212 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRRLRRLLRRLLLR
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLRRLLLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRRLRRLLRRLLLR.blank_if_entry
