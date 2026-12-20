import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLRLRLLRLLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨488,-37,6,9⟩,0x3cfbffffffef10,⟨[.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.left,.left,.right,.right,.left],by decide⟩,(1,1)⟩
def clock : Nat := 580981651
def period : Nat := 202

def a0 : Packed := ⟨(492,-37),.east,0x20202020000020a0a040200030c020c0600030b03090300030d0a0f0100030b0a0300000107000000000100000000⟩
def a64 : Packed := ⟨(492,-31),.east,0x40402020000040d0b060300050f051008000510070d060004110d110300040d0b0300000208000000000200000000⟩
def a128 : Packed := ⟨(490,-33),.west,0x50502020000060f0c06030006110812080108170d100701081812130400050f0d0400000209010000000200000000⟩
def a192 : Packed := ⟨(492,-33),.west,0x20202020000020a0a040200030c120c0603030b13091308030c1a0f1107030a1913130400050f0d0400000209010000000200000000⟩
def a202 : Packed := ⟨(493,-36),.east,0x20202020000020a0a040200030c120c0603030b13091308030d1a0f1107030b1a1313040107100d0400010409010000000200000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a202 10 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a202 period :=
  (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192))
theorem closes : band.checked a0 a202 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLRLRLLRLLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRLLRLLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLRLRLLRLLRRL.blank_if_entry
