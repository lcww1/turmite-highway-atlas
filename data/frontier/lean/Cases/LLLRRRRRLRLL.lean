import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRRRRLRLL
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨236,361,10,8⟩,0xffbffffffffeff8fc180,⟨[.left,.left,.left,.right,.right,.right,.right,.right,.left,.right,.left,.left],by decide⟩,(1,1)⟩
def clock : Nat := 394029471
def period : Nat := 162

def a0 : Packed := ⟨(236,365),.east,0x202020200000002020305070705030100020700010b000a070400020804090602000b080002060b07000800000000000308010a0000000000000100000000000000⟩
def a64 : Packed := ⟨(244,365),.east,0x2020303020200000003080908090806030100030c06040c010b0805000209070b0602000c090002060c0a020800000000000308030c0000000000000100000000000000⟩
def a128 : Packed := ⟨(240,367),.west,0x10100000000000202020305030202000002070b0c0a090806030102081009060d010b080502060b070c0803000c090003080d0a030900000000010509030c0000000000010200000000000000⟩
def a162 : Packed := ⟨(237,366),.east,0x20202020000000202030507070503010102070c0d0b0c0a07040202081009060e020b080502060b070c0803000c090003080d0a030900000000010509030c0000000000010200000000000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a128 64 := Zone.leg (by decide +kernel)
theorem part128 : band.Leg a128 a162 34 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a162 period :=
  (Zone.Leg.append part0 (Zone.Leg.append part64 part128))
theorem closes : band.checked a0 a162 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRRRRLRLL
#print axioms TurmiteLean.Highways.Frontier.LLLRRRRRLRLL.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRRRRLRLL.blank_if_entry
