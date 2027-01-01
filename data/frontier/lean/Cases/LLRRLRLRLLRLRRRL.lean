import Propagation

namespace TurmiteLean.Highways.Frontier.LLRRLRLRLLRLRRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨2061,-218,9,12⟩,0x303d3f9ffffff3f9fcfe7f3f9f8,⟨[.left,.left,.right,.right,.left,.right,.left,.right,.left,.left,.right,.left,.right,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 25102790461
def period : Nat := 216

def a0 : Packed := ⟨(2063,-208),.east,0x100000000000000000204000c00000000020404070b00000000020506080a0b0b0000010407090a0a080000010407090a0000000001040608080000000001020506060000000000010204040000000000000101010000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(2065,-216),.west,0x100000000000000000204000d00000000020405090c000000000205080a0a0b0b00000205080a0a0a0800000307090a0a000000000307090a080000000002050808070000000001040506050000000001020304020000000000010101010000000000000000000000⟩
def a128 : Packed := ⟨(2067,-216),.west,0x100000000000001010204000d00000001040505090c000000010306090a0a0b0b00010306090a0a0a08000205080a0a0a0000000307090a0a080000000307080908070000000204070706050000000103050504020000000101020201010000000000000000000000⟩
def a192 : Packed := ⟨(2063,-210),.west,0x10200000000000001020405000d000000010506070c0d0000000204060a0d0b0b0b02040406090a0a0a08020506080a0a0a0000010407090a0a080000010407090a08070000010406080807050000010205060605020000000102040402010000000001010101000000⟩
def a216 : Packed := ⟨(2065,-210),.east,0x10200000000000001020405000d000000010506070c0d0000000204070c0f0d0d0c020404070b0d0d0c09020506080a0b0b0000010407090a0a080000010407090a08070000010406080807050000010205060605020000000102040402010000000001010101000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a216 24 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a216 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a216 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLRRLRLRLLRLRRRL
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRLRRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLRRLRLRLLRLRRRL.blank_if_entry
