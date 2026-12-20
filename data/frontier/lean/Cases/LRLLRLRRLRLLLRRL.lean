import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨50,-650,11,10⟩,0x18033ce71fc3fe7fcfffffffffff,⟨[.left,.right,.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.left,.right,.right,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 394861408
def period : Nat := 212

def a0 : Packed := ⟨(52,-642),.north,0x100000106090900000000010000060a0a0000000000000005070800000000000000000406080c0a000000000000020609080600000000000001030402020303000000000001010101000000000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(56,-646),.south,0x1000002070a0a00000000010000070c0b00000000000000050809000000000000000106080a0e0b00000000000104080b0c0900000000000104050505050504000000010202020203030100000000000000000101000000000000000000000000⟩
def a128 : Packed := ⟨(58,-642),.north,0x1000002070a0a00000001020000070c0b00000000010201060909000000000000030508090a0e0b00000000040606090b0c0900000000040606060505050504000002060603020203030100000103030100000101000000000101000000000000⟩
def a192 : Packed := ⟨(50,-648),.north,0x1010000000000000000000203000002070a0a00000002030000070c0b0000000103030106090900000000010204060a0a0a0e0b000000000507080b0c0d09000000000406080b0906050504000002060807060404040100000103030101020203020000000101000000000101⟩
def a212 : Packed := ⟨(54,-644),.north,0x1010000000000000000000203000002070a0a00000002030000070c0b0000000103030106090900000000010204060a0a0b0f0b000000000507080b0d0e09000000000406080c0a06050504000002060908060505050200000103040202030304020000000101010100000101⟩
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
end TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRRL
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLLLRRL.blank_if_entry
