import Propagation

namespace TurmiteLean.Highways.Frontier.LRLRRRLLRRLRLLRR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨480,-544,10,9⟩,0x1d8ffbffffffeffbfeff3fc,⟨[.left,.right,.left,.right,.right,.right,.left,.left,.right,.right,.left,.right,.left,.left,.right,.right],by decide⟩,(2,-2)⟩
def clock : Nat := 1360021597
def period : Nat := 264

def a0 : Packed := ⟨(483,-536),.east,0x10300070100000000000001070103000f000000000107000d0a0a09000001040606080905030000010403030405040000000001030301010300000000000101000001000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(485,-538),.east,0x10405000702000000010303040a0406010f00010201030d060f0b0a09000002060a0a090905030000010504040505040000000001030301010300000000000101000001000000000000000000000000000000000000000000⟩
def a128 : Packed := ⟨(483,-542),.west,0x10405000803000000010303040b0607010f00010303040f07100c0a09000104090d0c0c0b05030001030806060907040000010202030504020300000000000104020001000000000000010100000000000000000000000000⟩
def a192 : Packed := ⟨(485,-538),.west,0x10405000803000000010303040b0608031000010305071009130e0b0a0001060e100f0f0c07040001030a09080a09060000010202040604030400000000000104030102000000000000010302000000000000000001010000⟩
def a256 : Packed := ⟨(485,-542),.west,0x10405000803000000010303040b0608031000010305071109130e0b0a00010711120f0f0c0704000107100c090a09060001040606070805030400010403030305040102000001030301010302000000000101000001010000⟩
def a264 : Packed := ⟨(485,-538),.east,0x10405000803000000010303040b060803100001030507110a130e0b0a0001071113100f0c0704000107100d0a0a09060001040606080905030400010403030405040102000001030301010302000000000101000001010000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a264 8 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a264 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 (Zone.Leg.append part192 part256)))
theorem closes : band.checked a0 a264 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LRLRRRLLRRLRLLRR
#print axioms TurmiteLean.Highways.Frontier.LRLRRRLLRRLRLLRR.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLRRRLLRRLRLLRR.blank_if_entry
