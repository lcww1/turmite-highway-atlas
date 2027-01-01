import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRLRRLRLRRLRRL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨-1997,696,10,6⟩,0xfc3fffffffffdff,⟨[.left,.left,.left,.right,.left,.right,.right,.left,.right,.left,.right,.right,.left,.right,.right,.left],by decide⟩,(-1,-1)⟩
def clock : Nat := 22614648699
def period : Nat := 130

def a0 : Packed := ⟨(-1988,701),.west,0xc090c0d0a0a000000000e0a0608070609070200080a0702030405060200040506020002020202000202020200000000000000000000000000000000⟩
def a64 : Packed := ⟨(-1996,697),.east,0xd0a0e0e0c0c000000000f0c08090b0a0a090502080b0803050606090702040508040002020305020202030300000000010200000000000000000000⟩
def a128 : Packed := ⟨(-1988,699),.east,0xd0a0f100d0c000000000f0c090c0d0a0a090502090e0a0608070609070206080a070203040506020304050602000202020200020202020000000000⟩
def a130 : Packed := ⟨(-1989,700),.west,0xd0a0f100d0c00000000100c090c0d0a0a0905020a0e0a0608070609070206080a070203040506020304050602000202020200020202020000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a130 2 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a130 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a130 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRLRRLRLRRLRRL
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRLRRLRRL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRLRRLRLRRLRRL.blank_if_entry
