import Propagation

namespace TurmiteLean.Highways.Frontier.LRLLRLRRLRLLRRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨377,-285,11,10⟩,0x180338e71fc3fc7fcffdffffffff,⟨[.left,.right,.left,.left,.right,.left,.right,.right,.left,.right,.left,.left,.right,.right,.left,.left],by decide⟩,(2,-2)⟩
def clock : Nat := 182751995
def period : Nat := 212

def a0 : Packed := ⟨(380,-277),.east,0x100000106090000000000010000060a0b0000000000000005070800000000000000000406080c00000000000000020609080600000000000001030402020400000000000001010101010100000000000000000000000000000000000000000000⟩
def a64 : Packed := ⟨(384,-285),.east,0x1000002070a0000000000010000070c0c00000000000000050809000000000000000106080a0d0000000000000105090b0b0800000000000105060505050500000001030302020202020100000102010000000000000000000001000000000000⟩
def a128 : Packed := ⟨(386,-279),.west,0x1010000000000000000000203000002070a0000000002030000070c0c00000001020301060909000000000101030508090a0d0000000000040606090b0b0800000000040606060505050500000002060603020202020100000103030100000000000000000101000000000000⟩
def a192 : Packed := ⟨(380,-283),.east,0x1010000000000000000000203000002070a0000000002030000070c0c0000000103030106090900000000010204060a0a0a0d00000000000507080b0c0c08000000000406080b0906050500000002060807060405050200000103030101030404020000000101000001010101⟩
def a212 : Packed := ⟨(382,-279),.east,0x1010000000000000000000203000002070a0000000002030000070c0c0000000103030106090a00000000010204060a0b0c0e00000000000507080c0e0d08000000000406080c0a06050500000002060908060505050200000103040202040404020000000101010101010101⟩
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
end TurmiteLean.Highways.Frontier.LRLLRLRRLRLLRRLL
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLLRRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LRLLRLRRLRLLRRLL.blank_if_entry
