import Propagation

namespace TurmiteLean.Highways.Frontier.LLLLLLRLRLLLLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨950,2,8,10⟩,0xfcfcfffffffffdfc3c3c,⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.right,.left,.left],by decide⟩,(2,2)⟩
def clock : Nat := 4800461891
def period : Nat := 452

def a0 : Packed := ⟨(950,5),.east,0x202020200000000020d0d040200000006020c030704000006030e0f040d000004010709000f000004080f08000000000003090400000000000004030000⟩
def a64 : Packed := ⟨(956,9),.east,0x70602020000000209120e07040000020a050d060b0500020a050e0f060f0002060107090010000004080f08000000000003090400000000000004030000⟩
def a128 : Packed := ⟨(956,7),.east,0x202020200000000020d0e0704000000041018120b050000040d050e080c0500020a050e0f060f0002060107090010000004080f08000000000003090400000000000004030000⟩
def a192 : Packed := ⟨(954,11),.west,0x20201000000000002090702020000000209120e0704000002091419120b0500020911070e080c0502040b060e0f060f0002060107090010000004080f08000000000003090400000000000004030000⟩
def a256 : Packed := ⟨(956,7),.east,0x202020200000000020d0d040200000006121b1207040000060f1a1d120b0500020a13070e080c0502040b060e0f060f0002060107090010000004080f08000000000003090400000000000004030000⟩
def a320 : Packed := ⟨(952,5),.west,0x202020200000000020d0d040200000006121b120704000006121d1d120b0500041016070e080c0504070c060e0f060f00020702080900100000040d1509000000000209100700000000020206050000⟩
def a384 : Packed := ⟨(954,3),.west,0x202020200000000020d0d040200000006121c130704000006131e1f140b05000411170910080c0504080f080e0f060f000309040b0c0010000004121d0c00000000040f150700000000040406050000⟩
def a448 : Packed := ⟨(950,9),.west,0x202020200000000020d0d040200000006121c130704020106131e1f140d080104111709150f0f0604080f0813150810000309040d0e0010000004131f0d000000000613170800000000060708060000⟩
def a452 : Packed := ⟨(952,7),.east,0x202020200000000020d0d040200000006121c130704020206131e1f140d090204111709150f100604080f0813150810000309040d0e0010000004131f0d000000000613170800000000060708060000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a192 64 := Zone.leg (by decide +kernel)
theorem part192 : band.Leg a192 a256 64 := Zone.leg (by decide +kernel)
theorem part256 : band.Leg a256 a320 64 := Zone.leg (by decide +kernel)
theorem part320 : band.Leg a320 a384 64 := Zone.leg (by decide +kernel)
theorem part384 : band.Leg a384 a448 64 := Zone.leg (by decide +kernel)
theorem part448 : band.Leg a448 a452 4 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a452 period :=
  (Zone.Leg.append (Zone.Leg.append (Zone.Leg.append part0 part64) (Zone.Leg.append part128 part192)) (Zone.Leg.append (Zone.Leg.append part256 part320) (Zone.Leg.append part384 part448)))
theorem closes : band.checked a0 a452 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLLLLRLRLLLLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLRLLLLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLLLLRLRLLLLRLL.blank_if_entry
