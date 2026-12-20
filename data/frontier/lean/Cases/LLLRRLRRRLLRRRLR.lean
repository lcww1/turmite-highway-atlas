import Propagation

namespace TurmiteLean.Highways.Frontier.LLLRRLRRRLLRRRLR
set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

def band : Zone := ⟨⟨261,428,8,7⟩,0xfcfefefcfef770,⟨[.left,.left,.left,.right,.right,.left,.right,.right,.right,.left,.left,.right,.right,.right,.left,.right],by decide⟩,(1,1)⟩
def clock : Nat := 494565430
def period : Nat := 114

def a0 : Packed := ⟨(261,429),.north,0x202020200000000020807040301000002080d0a0800000002060b01000b00000105090004020c0001030b00000000⟩
def a64 : Packed := ⟨(267,429),.south,0x303020201010000040a090705020000040a100f0a00000004090e03010c0000020b0e0004030d0002070e00000000⟩
def a114 : Packed := ⟨(262,430),.north,0x202020200000000020807040301010002080d0a0806020002060b11100b00000105090e04020c0001030b0e0005040d0002070e00000000⟩
theorem part0 : band.Leg a0 a64 64 := Zone.leg (by decide +kernel)
theorem part64 : band.Leg a64 a114 50 := Zone.leg (by decide +kernel)

theorem onePeriod : band.Leg a0 a114 period :=
  (Zone.Leg.append part0 part64)
theorem closes : band.checked a0 a114 = true := by decide +kernel
theorem continuation (s : State) (hit : band.Entry a0 s) : band.Tail period s :=
  Zone.certify onePeriod closes (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) hit
theorem prepared : band.Tail period (band.expand a0) :=
  continuation _ (Zone.prepared band a0)
theorem blank_if_entry (hit : band.Entry a0 (orbit band.word clock)) :
    ∀ k j, j<period → (orbit band.word (clock+period*k+j)).observe =
      translate band.drift k (orbit band.word (clock+j)).observe :=
  Zone.fromBlank continuation hit
end TurmiteLean.Highways.Frontier.LLLRRLRRRLLRRRLR
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRRRLLRRRLR.prepared
#print axioms TurmiteLean.Highways.Frontier.LLLRRLRRRLLRRRLR.blank_if_entry
